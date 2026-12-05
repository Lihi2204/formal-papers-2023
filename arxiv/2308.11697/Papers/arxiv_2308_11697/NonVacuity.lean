module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian J. Dukes, Brian Shotwell, "A family
   of repulsive neutral conductor geometries via abstract vector spaces", arXiv:2308.11697 (v1),
   https://arxiv.org/abs/2308.11697v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11697.DipoleRepulsion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module proves that the hypotheses of the main repulsion and scaling theorems in
`Papers.arxiv_2308_11697` are jointly inhabited on concrete, non-degenerate intended-domain
objects:

1. **Concrete $L^2(\Omega)$ Hilbert space on `pointChargeSurface k R`**: on the curve-supported
   continuous measure $\mu$ along `pointChargeSurface k R` (`EuclideanSpace ℝ (Fin 3)`), the
   literal `MeasureTheory.Lp ℝ 2 (μ.restrict (pointChargeSurface k R))` classes of
   `constPotential`, `monopolePotential`, and `dipolePotential` with a non-scalar symmetric
   positive-definite multiplication operator $S$ jointly satisfy all hypotheses of
   `pointChargeForceZ_pos` and `pointCharge_equilibrium_and_repulsion`.
2. **Concrete regularized Coulomb-kernel operator on `dipoleSurface k R`**: on distinct surface
   points $\vec{r}_1, \vec{r}_2 \in \Omega_{\mathrm{dipole}}(k, R)$, the symmetric
   positive-definite operator built from the actual off-diagonal Coulomb kernel
   `coulombKernel r₁ r₂` jointly satisfies all hypotheses of `dipoleForceZ_pos` and
   `dipole_equilibrium_and_repulsion`.
3. **Infinite-dimensional non-surjective Hilbert-space operator on $\ell^2(\mathbb{N})$**: the
   diagonal operator $(S x)_n = x_n / (n + 1)$ on `lp (fun _ : ℕ ↦ ℝ) 2` is symmetric, positive
   definite, and **not surjective** (`validPotentials S ≠ ⊤`, faithfully realizing Section II.B
   and Appendix A), while jointly satisfying all hypotheses of `pointChargeForceZ_pos`.
4. **Concrete dilation scaling witness**: joint non-vacuity of both Appendix B ($R^{-2}$) and
   Section III.B Casimir ($R^{-4}$) dilation scaling laws.

## Main declarations

- `Papers.arxiv_2308_11697.concrete_pointChargeSurface_lp_joint_nonvacuity`
- `Papers.arxiv_2308_11697.concrete_dipoleSurface_coulomb_joint_nonvacuity`
- `Papers.arxiv_2308_11697.infdim_nonsurjective_joint_nonvacuity`
- `Papers.arxiv_2308_11697.concrete_dilation_scaling_joint_nonvacuity`
- `Papers.arxiv_2308_11697.concrete_dipole_dilation_scaling_joint_nonvacuity`
-/

public section

namespace Papers.arxiv_2308_11697

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### 1. Regularized Coulomb-Kernel Witness on `dipoleSurface k R` -/

/-- Two-point regularized Coulomb operator on `EuclideanSpace ℝ (Fin 2)` using the off-diagonal
Coulomb kernel $K = S(\vec{r}_1, \vec{r}_2) = 1 / \|\vec{r}_1 - \vec{r}_2\|$ with diagonal
regularization $2 K$:
$(S v)_0 = 2 K v_0 + K v_1$, $(S v)_1 = K v_0 + 2 K v_1$. -/
private noncomputable def twoPointCoulombOp (K : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![2 * K * v 0 + K * v 1, K * v 0 + 2 * K * v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma twoPointCoulombOp_isSymmetric (K : ℝ) :
    (twoPointCoulombOp K).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    twoPointCoulombOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma twoPointCoulombOp_isPosDef {K : ℝ} (hK : 0 < K) :
    IsPosDef (twoPointCoulombOp K) := by
  rw [isPosDef_iff]
  intro v hv
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    twoPointCoulombOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hsum : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hquad : (2 * K * v 0 + K * v 1) * v 0 + (K * v 0 + 2 * K * v 1) * v 1 =
      K * ((v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [hquad]
  have hpos : 0 < (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 0 + v 1)]
  exact mul_pos hK hpos

private lemma mem_validPotentials_twoPointCoulombOp {K : ℝ} (hK : 0 < K)
    (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ validPotentials (twoPointCoulombOp K) := by
  rw [mem_validPotentials_iff]
  have hK_ne : K ≠ 0 := ne_of_gt hK
  refine ⟨WithLp.toLp 2 ![(2 * y 0 - y 1) / (3 * K), (2 * y 1 - y 0) / (3 * K)], ?_⟩
  ext i
  fin_cases i
  · change 2 * K * ((2 * y 0 - y 1) / (3 * K)) + K * ((2 * y 1 - y 0) / (3 * K)) = y 0
    field_simp
    ring
  · change K * ((2 * y 0 - y 1) / (3 * K)) + 2 * K * ((2 * y 1 - y 0) / (3 * K)) = y 1
    field_simp
    ring

/-- Concrete intended-domain non-vacuity for dipole repulsion (`dipoleForceZ_pos` and
`dipole_equilibrium_and_repulsion`) on `dipoleSurface k R` (`EuclideanSpace ℝ (Fin 3)`): for every
$k \in (0, 1)$ and $R > 0$, using the distinct surface points `pointChargeApex R` and
`dipoleCritPoint k R` and the symmetric positive-definite regularized Coulomb operator built from
the actual off-diagonal kernel $K = \mathrm{coulombKernel}(\vec{r}_1, \vec{r}_2) > 0$, all
hypotheses hold jointly and yield a strictly positive repulsive dipole force $F_z > 0$. -/
theorem concrete_dipoleSurface_coulomb_joint_nonvacuity {k R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    ∃ r₁ ∈ dipoleSurface k R, ∃ r₂ ∈ dipoleSurface k R, r₁ ≠ r₂ ∧
      let F := EuclideanSpace ℝ (Fin 2)
      let K := coulombKernel r₁ r₂
      ∃ (S : F →ₗ[ℝ] F) (_hSymm : S.IsSymmetric) (hS : IsPosDef S)
        (c d q : validPotentials S),
        (∀ v : F, S v 0 = 2 * K * v 0 + K * v 1 ∧ S v 1 = K * v 0 + 2 * K * v 1) ∧
        (c : F) = WithLp.toLp 2 ![constPotential r₁, constPotential r₂] ∧
        (d : F) = WithLp.toLp 2 ![dipolePotential r₁, dipolePotential r₂] ∧
        (q : F) = WithLp.toLp 2 ![quadrupolePotential r₁, quadrupolePotential r₂] ∧
        c ≠ 0 ∧ 0 < k * R ^ 2 ∧ 0 < (1 - k) * R ^ 3 ∧
        (k * R ^ 2) • d + ((1 - k) * R ^ 3) • q = (1 : ℝ) • c ∧
        (∀ α : ℝ, d ≠ α • c) ∧
        0 < dipoleForceZ S hS c d q := by
  rcases dipoleSurface_dipole_nonconstant hk₀ hk₁ hR with ⟨r₁, hr₁, r₂, hr₂, hd_ne⟩
  have hr_ne : r₁ ≠ r₂ := by
    intro h
    subst h
    exact hd_ne rfl
  have hK : 0 < coulombKernel r₁ r₂ := coulombKernel_pos hr_ne
  refine ⟨r₁, hr₁, r₂, hr₂, hr_ne, ?_⟩
  dsimp only
  set F := EuclideanSpace ℝ (Fin 2)
  set K := coulombKernel r₁ r₂
  set S : F →ₗ[ℝ] F := twoPointCoulombOp K
  have hSymm : S.IsSymmetric := twoPointCoulombOp_isSymmetric K
  have hS : IsPosDef S := twoPointCoulombOp_isPosDef hK
  have hS_form : ∀ v : F, S v 0 = 2 * K * v 0 + K * v 1 ∧ S v 1 = K * v 0 + 2 * K * v 1 :=
    fun _ ↦ ⟨rfl, rfl⟩
  let c₀ : F := WithLp.toLp 2 ![constPotential r₁, constPotential r₂]
  let d₀ : F := WithLp.toLp 2 ![dipolePotential r₁, dipolePotential r₂]
  let q₀ : F := WithLp.toLp 2 ![quadrupolePotential r₁, quadrupolePotential r₂]
  let c : validPotentials S := ⟨c₀, mem_validPotentials_twoPointCoulombOp hK c₀⟩
  let d : validPotentials S := ⟨d₀, mem_validPotentials_twoPointCoulombOp hK d₀⟩
  let q : validPotentials S := ⟨q₀, mem_validPotentials_twoPointCoulombOp hK q₀⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    have h1 : (c : F) 0 = 0 := by simp [h0]
    have h2 : (c : F) 0 = 1 := by simp [c, c₀]
    linarith
  have hk₁_pos : 0 < k * R ^ 2 := mul_pos hk₀ (sq_pos_of_pos hR)
  have hk₂_pos : 0 < (1 - k) * R ^ 3 := mul_pos (sub_pos.2 hk₁) (pow_pos hR 3)
  have h_constr : (k * R ^ 2) • d + ((1 - k) * R ^ 3) • q = (1 : ℝ) • c := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change (k * R ^ 2) * dipolePotential r₁ + ((1 - k) * R ^ 3) * quadrupolePotential r₁ =
        1 * constPotential r₁
      rw [one_mul]
      exact dipoleSurface_satisfies_constraint k R hr₁
    · change (k * R ^ 2) * dipolePotential r₂ + ((1 - k) * R ^ 3) * quadrupolePotential r₂ =
        1 * constPotential r₂
      rw [one_mul]
      exact dipoleSurface_satisfies_constraint k R hr₂
  have hd_nonconst : ∀ α : ℝ, d ≠ α • c := by
    intro α hEq
    have hval := congrArg Subtype.val hEq
    have h0 : dipolePotential r₁ = α * constPotential r₁ := congrArg (fun v : F ↦ v 0) hval
    have h1 : dipolePotential r₂ = α * constPotential r₂ := congrArg (fun v : F ↦ v 1) hval
    rw [constPotential_apply] at h0 h1
    exact hd_ne (h0.trans h1.symm)
  exact ⟨S, hSymm, hS, c, d, q, hS_form, rfl, rfl, rfl, hc_ne, hk₁_pos, hk₂_pos, h_constr,
    hd_nonconst, dipoleForceZ_pos hSymm hS hc_ne hk₁_pos hk₂_pos h_constr hd_nonconst⟩

/-! ### 2. Concrete $L^2(\Omega)$ Hilbert Space Witness on `pointChargeSurface k R` -/

/-- Auxiliary continuous curve `cθ ↦ pointChargePointAtCos k R cθ` on `[1/4, 3/4]` into
`pointChargeSurface k R`, used to push forward Lebesgue measure to a continuous finite surface
measure supported on `pointChargeSurface k R`. -/
private lemma continuousOn_pointChargePointAtCos (k R : ℝ) :
    ContinuousOn (pointChargePointAtCos k R) (Icc (1 / 4 : ℝ) (3 / 4)) := by
  have hfun : pointChargePointAtCos k R =
      fun cθ ↦ WithLp.toLp 2 ![pointChargeRadius k R cθ * Real.sqrt (1 - cθ ^ 2), 0,
        -pointChargeRadius k R cθ * cθ] := by
    ext cθ i
    rw [pointChargePointAtCos_def]
    fin_cases i <;> simp
  rw [hfun]
  have h_toLp : Continuous (WithLp.toLp (2 : ENNReal) : (Fin 3 → ℝ) → Vec3) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
  refine h_toLp.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i
  have hrad : Continuous (pointChargeRadius k R) := by
    have h : pointChargeRadius k R =
        fun cθ ↦ R * ((k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2) := by
      ext cθ; exact pointChargeRadius_def k R cθ
    rw [h]
    fun_prop
  fin_cases i
  · change ContinuousOn (fun cθ ↦ pointChargeRadius k R cθ * Real.sqrt (1 - cθ ^ 2)) _
    fun_prop
  · change ContinuousOn (fun _ ↦ (0 : ℝ)) _
    fun_prop
  · change ContinuousOn (fun cθ ↦ -pointChargeRadius k R cθ * cθ) _
    fun_prop

private lemma measurable_pointChargePointAtCos (k R : ℝ) :
    Measurable (pointChargePointAtCos k R) := by
  have hfun : pointChargePointAtCos k R =
      fun cθ ↦ WithLp.toLp 2 ![pointChargeRadius k R cθ * Real.sqrt (1 - cθ ^ 2), 0,
        -pointChargeRadius k R cθ * cθ] := by
    ext cθ i
    rw [pointChargePointAtCos_def]
    fin_cases i <;> simp
  rw [hfun]
  have h_toLp : Measurable (WithLp.toLp (2 : ENNReal) : (Fin 3 → ℝ) → Vec3) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable
  refine h_toLp.comp ?_
  rw [measurable_pi_iff]
  intro i
  have hrad : Measurable (pointChargeRadius k R) := by
    have h : pointChargeRadius k R =
        fun cθ ↦ R * ((k + Real.sqrt (k ^ 2 + 4 * (1 - k) * cθ)) / 2) := by
      ext cθ; exact pointChargeRadius_def k R cθ
    rw [h]
    fun_prop
  fin_cases i
  · change Measurable (fun cθ ↦ pointChargeRadius k R cθ * Real.sqrt (1 - cθ ^ 2))
    fun_prop
  · change Measurable (fun _ ↦ (0 : ℝ))
    fun_prop
  · change Measurable (fun cθ ↦ -pointChargeRadius k R cθ * cθ)
    fun_prop

private lemma measurable_constPotential : Measurable constPotential := by
  have h : constPotential = fun _ : Vec3 ↦ (1 : ℝ) := by
    ext r; exact constPotential_apply r
  rw [h]
  exact measurable_const

private lemma measurable_cosTheta : Measurable cosTheta := by
  have h : cosTheta = fun r : Vec3 ↦ -(r 2) / ‖r‖ := by
    ext r
    rw [cosTheta_def, zCoord_apply, radius_def]
  rw [h]
  fun_prop

private lemma measurable_monopolePotential : Measurable monopolePotential := by
  have h : monopolePotential = fun r : Vec3 ↦ 1 / ‖r‖ := by
    ext r
    rw [monopolePotential_def, radius_def]
  rw [h]
  fun_prop

private lemma measurable_dipolePotential : Measurable dipolePotential := by
  have h : dipolePotential = fun r : Vec3 ↦ cosTheta r / ‖r‖ ^ 2 := by
    ext r
    rw [dipolePotential_def, radius_def]
  rw [h]
  exact measurable_cosTheta.div (continuous_norm.measurable.pow_const 2)

/-- Concrete intended-domain non-vacuity on the canonical Mathlib $L^2$ Hilbert space
`MeasureTheory.Lp ℝ 2 (μ.restrict (pointChargeSurface k R))`: for every $k \in (0, 1)$ and $R > 0$,
there exists a non-zero finite Borel measure $\mu$ supported on `pointChargeSurface k R` such that
the literal $L^2(\Omega)$ classes of `constPotential`, `monopolePotential`, and `dipolePotential`
together with the non-scalar multiplication operator $S f = (\cos\theta) f$ satisfy all hypotheses
of `pointChargeForceZ_pos` and yield a strictly positive repulsive force $F_z > 0$. -/
theorem concrete_pointChargeSurface_lp_joint_nonvacuity {k R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    ∃ (μ : Measure Vec3),
      let Ω := pointChargeSurface k R
      let F := Lp ℝ 2 (μ.restrict Ω)
      ∃ (hc_lp : MemLp constPotential 2 (μ.restrict Ω))
        (hm_lp : MemLp monopolePotential 2 (μ.restrict Ω))
        (hd_lp : MemLp dipolePotential 2 (μ.restrict Ω))
        (S : F →ₗ[ℝ] F) (_hSymm : S.IsSymmetric) (hS : IsPosDef S)
        (hc_mem : hc_lp.toLp constPotential ∈ validPotentials S)
        (hm_mem : hm_lp.toLp monopolePotential ∈ validPotentials S)
        (hd_mem : hd_lp.toLp dipolePotential ∈ validPotentials S),
        let c : validPotentials S := ⟨hc_lp.toLp constPotential, hc_mem⟩
        let m : validPotentials S := ⟨hm_lp.toLp monopolePotential, hm_mem⟩
        let d : validPotentials S := ⟨hd_lp.toLp dipolePotential, hd_mem⟩
        c ≠ 0 ∧ 0 < k * R ∧ 0 < (1 - k) * R ^ 2 ∧
        (k * R) • m + ((1 - k) * R ^ 2) • d = (1 : ℝ) • c ∧
        (∀ α : ℝ, m ≠ α • c) ∧
        0 < pointChargeForceZ S hS c m d := by
  let I : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  let γ : ℝ → Vec3 := pointChargePointAtCos k R
  let ν : Measure ℝ := volume.restrict I
  let μ : Measure Vec3 := Measure.map γ ν
  have hγ_meas : Measurable γ := measurable_pointChargePointAtCos k R
  have hI_fin : volume I < ⊤ := by
    simp [I, Real.volume_Icc]
  have : IsFiniteMeasure ν := ⟨by simp [ν, hI_fin]⟩
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν γ
  have hγ_mem : ∀ t ∈ I, γ t ∈ pointChargeSurface k R := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
    have ht_le : t ≤ 1 := le_trans ht.2 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact (pointChargePointAtCos_mem_surface hk₀ hk₁ hR ht_pos ht_le).2.2
  have hγ_cos : ∀ t ∈ I, cosTheta (γ t) = t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
    have ht_le : t ≤ 1 := le_trans ht.2 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact (pointChargePointAtCos_mem_surface hk₀ hk₁ hR ht_pos ht_le).2.1
  have hγ_rad : ∀ t ∈ I, radius (γ t) = pointChargeRadius k R t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
    have ht_le : t ≤ 1 := le_trans ht.2 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact (pointChargePointAtCos_mem_surface hk₀ hk₁ hR ht_pos ht_le).1
  let Ω := pointChargeSurface k R
  let μΩ : Measure Vec3 := μ.restrict Ω
  have : IsFiniteMeasure μΩ := inferInstance
  have hae_img : ∀ᵐ r ∂μΩ, r ∈ γ '' I := by
    have h_meas_img : MeasurableSet (γ '' I) :=
      (isCompact_Icc.image_of_continuousOn (continuousOn_pointChargePointAtCos k R)).measurableSet
    have h_zero : μ (γ '' I)ᶜ = 0 := by
      rw [Measure.map_apply hγ_meas h_meas_img.compl]
      have hpre : γ ⁻¹' (γ '' I)ᶜ ∩ I = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_empty_iff_false,
          iff_false, not_and]
        intro hnot ht
        exact hnot ⟨t, ht, rfl⟩
      rw [Measure.restrict_apply (hγ_meas h_meas_img.compl), hpre, measure_empty]
    have h_ae_μ : ∀ᵐ r ∂μ, r ∈ γ '' I := by
      rw [ae_iff]
      exact h_zero
    exact ae_restrict_of_ae h_ae_μ
  have h_rmin_pos : 0 < pointChargeRadius k R (1 / 4) :=
    pointChargeRadius_pos hk₀ hk₁ hR (by norm_num)
  have h_bounds : ∀ᵐ r ∂μΩ, r ∈ Ω ∧ (1 / 4 : ℝ) ≤ cosTheta r ∧ cosTheta r ≤ 3 / 4 ∧
      pointChargeRadius k R (1 / 4) ≤ radius r := by
    filter_upwards [hae_img] with r hr
    rcases hr with ⟨t, ht, rfl⟩
    refine ⟨hγ_mem t ht, ?_, ?_, ?_⟩
    · rw [hγ_cos t ht]; exact ht.1
    · rw [hγ_cos t ht]; exact ht.2
    · rw [hγ_rad t ht]
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (pointChargeRadius_strictMono hk₀ hk₁ hR (by norm_num)
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1) hlt)
  have h_memLp_of_bd : ∀ (f : Vec3 → ℝ) (C : ℝ), Measurable f →
      (∀ᵐ r ∂μΩ, ‖f r‖ ≤ C) → MemLp f 2 μΩ :=
    fun f C hf hbd ↦ MemLp.of_bound hf.aestronglyMeasurable C hbd
  have hc_lp : MemLp constPotential 2 μΩ :=
    h_memLp_of_bd constPotential 1 measurable_constPotential
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hm_lp : MemLp monopolePotential 2 μΩ := by
    refine h_memLp_of_bd monopolePotential (1 / pointChargeRadius k R (1 / 4))
      measurable_monopolePotential ?_
    filter_upwards [h_bounds] with r hr
    rw [monopolePotential_def, Real.norm_eq_abs, abs_of_pos (one_div_pos.2
      (lt_of_lt_of_le h_rmin_pos hr.2.2.2))]
    exact one_div_le_one_div_of_le h_rmin_pos hr.2.2.2
  have hd_lp : MemLp dipolePotential 2 μΩ := by
    refine h_memLp_of_bd dipolePotential (1 / pointChargeRadius k R (1 / 4) ^ 2)
      measurable_dipolePotential ?_
    filter_upwards [h_bounds] with r hr
    have hrad_pos : 0 < radius r := lt_of_lt_of_le h_rmin_pos hr.2.2.2
    rw [Real.norm_eq_abs]
    calc
      |dipolePotential r| ≤ 1 / radius r ^ 2 := abs_dipolePotential_le r
      _ ≤ 1 / pointChargeRadius k R (1 / 4) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos h_rmin_pos)
          (pow_le_pow_left₀ (le_of_lt h_rmin_pos) hr.2.2.2 2)
  have h_mul_memLp : ∀ f : Lp ℝ 2 μΩ, MemLp (fun r ↦ cosTheta r * f r) 2 μΩ := by
    intro f
    have hsm : AEStronglyMeasurable (fun r ↦ cosTheta r * f r) μΩ :=
      measurable_cosTheta.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    refine (Lp.memLp f).mono hsm ?_
    filter_upwards [h_bounds] with r hr
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hr.2.1)]
    calc
      cosTheta r * ‖f r‖ ≤ 1 * ‖f r‖ :=
        mul_le_mul_of_nonneg_right (le_trans hr.2.2.1 (by norm_num)) (norm_nonneg _)
      _ = ‖f r‖ := one_mul _
  let S : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 2 μΩ :=
    { toFun := fun f ↦ (h_mul_memLp f).toLp (fun r ↦ cosTheta r * f r)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(h_mul_memLp (f + g)).coeFn_toLp, (h_mul_memLp f).coeFn_toLp,
          (h_mul_memLp g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((h_mul_memLp f).toLp _) ((h_mul_memLp g).toLp _)] with
          r hfg hf hg hadd1 hadd2
        simp only [Pi.add_apply] at hadd1 hadd2 ⊢
        rw [hfg, hadd2, hf, hg, hadd1]
        ring
      map_smul' := fun a f ↦ by
        apply Lp.ext
        filter_upwards [(h_mul_memLp (a • f)).coeFn_toLp, (h_mul_memLp f).coeFn_toLp,
          Lp.coeFn_smul a f, Lp.coeFn_smul a ((h_mul_memLp f).toLp _)] with r haf hf hs1 hs2
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hs1 hs2 ⊢
        rw [haf, hs2, hf, hs1]
        ring }
  have hS_coe : ∀ f : Lp ℝ 2 μΩ, S f =ᵐ[μΩ] fun r ↦ cosTheta r * f r :=
    fun f ↦ (h_mul_memLp f).coeFn_toLp
  have hSymm : S.IsSymmetric := by
    intro f g
    rw [lp_inner_eq_surfaceInner, lp_inner_eq_surfaceInner, surfaceInner_def, surfaceInner_def]
    apply integral_congr_ae
    filter_upwards [hS_coe f, hS_coe g] with r hf hg
    rw [hf, hg]
    ring
  have hS : IsPosDef S := by
    rw [isPosDef_iff]
    intro f hf
    rw [lp_inner_eq_surfaceInner, surfaceInner_def]
    have h_ae : (fun r ↦ f r * (S f) r) =ᵐ[μΩ] fun r ↦ cosTheta r * (f r) ^ 2 := by
      filter_upwards [hS_coe f] with r hr
      rw [hr]
      ring
    rw [integral_congr_ae h_ae]
    have h_int_f2 : Integrable (fun r ↦ (f r) ^ 2) μΩ := by
      refine ((Lp.memLp f).integrable_mul (Lp.memLp f)).congr ?_
      exact Filter.Eventually.of_forall fun r ↦ by simp [Pi.mul_apply, sq]
    have h_int_Sf : Integrable (fun r ↦ cosTheta r * (f r) ^ 2) μΩ := by
      have h1 : Integrable (fun r ↦ f r * (S f) r) μΩ :=
        ((Lp.memLp f).integrable_mul (Lp.memLp (S f))).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact h1.congr h_ae
    have h_le : (1 / 4 : ℝ) * ∫ r, (f r) ^ 2 ∂μΩ ≤ ∫ r, cosTheta r * (f r) ^ 2 ∂μΩ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (h_int_f2.const_mul (1 / 4)) h_int_Sf ?_
      filter_upwards [h_bounds] with r hr
      exact mul_le_mul_of_nonneg_right hr.2.1 (sq_nonneg _)
    have h_pos_norm : 0 < ∫ r, (f r) ^ 2 ∂μΩ := by
      have hinner : 0 < ⟪f, f⟫ := real_inner_self_pos.2 hf
      rw [lp_inner_eq_surfaceInner, surfaceInner_def] at hinner
      simpa [sq] using hinner
    linarith
  have h_div_mem : ∀ (f : Vec3 → ℝ) (hf : MemLp f 2 μΩ) (hf_meas : Measurable f) (C : ℝ),
      (∀ᵐ r ∂μΩ, ‖f r‖ ≤ C) → hf.toLp f ∈ validPotentials S := by
    intro f hf hf_meas C hC
    rw [mem_validPotentials_iff]
    have hdiv_lp : MemLp (fun r ↦ f r / cosTheta r) 2 μΩ := by
      refine h_memLp_of_bd (fun r ↦ f r / cosTheta r) (4 * C)
        (hf_meas.div measurable_cosTheta) ?_
      filter_upwards [h_bounds, hC] with r hr hfr
      have hcos_pos : 0 < cosTheta r := lt_of_lt_of_le (by norm_num) hr.2.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
      have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) hfr
      have : ‖f r‖ ≤ C := hfr
      rw [Real.norm_eq_abs] at this
      nlinarith
    refine ⟨hdiv_lp.toLp (fun r ↦ f r / cosTheta r), ?_⟩
    apply Lp.ext
    filter_upwards [hS_coe (hdiv_lp.toLp _), hdiv_lp.coeFn_toLp, hf.coeFn_toLp, h_bounds] with
      r hSr hdiv hfr hr
    have hcos_ne : cosTheta r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hr.2.1)
    rw [hSr, hdiv, hfr, mul_div_cancel₀ _ hcos_ne]
  have hc_mem : hc_lp.toLp constPotential ∈ validPotentials S :=
    h_div_mem constPotential hc_lp measurable_constPotential 1
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hm_mem : hm_lp.toLp monopolePotential ∈ validPotentials S := by
    refine h_div_mem monopolePotential hm_lp measurable_monopolePotential
      (1 / pointChargeRadius k R (1 / 4)) ?_
    filter_upwards [h_bounds] with r hr
    rw [monopolePotential_def, Real.norm_eq_abs, abs_of_pos (one_div_pos.2
      (lt_of_lt_of_le h_rmin_pos hr.2.2.2))]
    exact one_div_le_one_div_of_le h_rmin_pos hr.2.2.2
  have hd_mem : hd_lp.toLp dipolePotential ∈ validPotentials S := by
    refine h_div_mem dipolePotential hd_lp measurable_dipolePotential
      (1 / pointChargeRadius k R (1 / 4) ^ 2) ?_
    filter_upwards [h_bounds] with r hr
    rw [Real.norm_eq_abs]
    calc
      |dipolePotential r| ≤ 1 / radius r ^ 2 := abs_dipolePotential_le r
      _ ≤ 1 / pointChargeRadius k R (1 / 4) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos h_rmin_pos)
          (pow_le_pow_left₀ (le_of_lt h_rmin_pos) hr.2.2.2 2)
  refine ⟨μ, hc_lp, hm_lp, hd_lp, S, hSymm, hS, hc_mem, hm_mem, hd_mem, ?_⟩
  dsimp only
  let c : validPotentials S := ⟨hc_lp.toLp constPotential, hc_mem⟩
  let m : validPotentials S := ⟨hm_lp.toLp monopolePotential, hm_mem⟩
  let d : validPotentials S := ⟨hd_lp.toLp dipolePotential, hd_mem⟩
  have h_Ω_meas : MeasurableSet Ω := by
    have h_eq_Ω : Ω = {r : Vec3 | zCoord r < 0} ∩
        {r : Vec3 | k * (R / radius r) + (1 - k) * (R / radius r) ^ 2 * cosTheta r = 1} := by
      ext r
      exact mem_pointChargeSurface_iff k R r
    rw [h_eq_Ω]
    have h1 : MeasurableSet {r : Vec3 | zCoord r < 0} :=
      measurableSet_lt (by
        have : zCoord = fun r : Vec3 ↦ r 2 := by ext r; exact zCoord_apply r
        rw [this]; fun_prop) measurable_const
    have h2 : MeasurableSet {r : Vec3 | k * (R / radius r) +
        (1 - k) * (R / radius r) ^ 2 * cosTheta r = 1} := by
      refine measurableSet_eq_fun ?_ measurable_const
      have hrad : Measurable radius := by
        have : radius = fun r : Vec3 ↦ ‖r‖ := by ext r; exact radius_def r
        rw [this]; exact continuous_norm.measurable
      exact (measurable_const.mul (measurable_const.div hrad)).add
        ((measurable_const.mul ((measurable_const.div hrad).pow_const 2)).mul
          measurable_cosTheta)
    exact h1.inter h2
  have h_μΩ_pos : 0 < μΩ univ := by
    have h_eq : μΩ univ = ν (γ ⁻¹' Ω) := by
      rw [Measure.restrict_apply_univ, Measure.map_apply hγ_meas h_Ω_meas]
    rw [h_eq]
    have hsub : I ⊆ γ ⁻¹' Ω := fun t ht ↦ hγ_mem t ht
    have h_I_pos : (0 : ENNReal) < ν I := by
      rw [Measure.restrict_apply_self]
      simp [I, Real.volume_Icc]
      norm_num
    exact lt_of_lt_of_le h_I_pos (measure_mono hsub)
  have hc_ne : c ≠ 0 := by
    intro h0
    have hcoe : (hc_lp.toLp constPotential : Vec3 → ℝ) =ᵐ[μΩ] (0 : Vec3 → ℝ) := by
      have hval : hc_lp.toLp constPotential = 0 := congrArg Subtype.val h0
      rw [hval]
      exact Lp.coeFn_zero ℝ 2 μΩ
    have h10 : ∀ᵐ r ∂μΩ, (1 : ℝ) = 0 := by
      filter_upwards [hc_lp.coeFn_toLp, hcoe] with r hr1 hr0
      rw [constPotential_apply] at hr1
      simp only [Pi.zero_apply] at hr0
      linarith
    have h_empty : μΩ univ = 0 := by
      have : {r : Vec3 | ¬((1 : ℝ) = 0)} = univ := by ext r; simp
      rw [ae_iff, this] at h10
      exact h10
    exact ne_of_gt h_μΩ_pos h_empty
  have hk₁_pos : 0 < k * R := mul_pos hk₀ hR
  have hk₂_pos : 0 < (1 - k) * R ^ 2 := mul_pos (sub_pos.2 hk₁) (sq_pos_of_pos hR)
  have h_constr : (k * R) • m + ((1 - k) * R ^ 2) • d = (1 : ℝ) • c := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((k * R) • hm_lp.toLp monopolePotential)
        (((1 - k) * R ^ 2) • hd_lp.toLp dipolePotential),
      Lp.coeFn_smul (k * R) (hm_lp.toLp monopolePotential),
      Lp.coeFn_smul ((1 - k) * R ^ 2) (hd_lp.toLp dipolePotential),
      Lp.coeFn_smul (1 : ℝ) (hc_lp.toLp constPotential),
      hm_lp.coeFn_toLp, hd_lp.coeFn_toLp, hc_lp.coeFn_toLp, h_bounds] with
      r hadd hsm1 hsm2 hsm3 hmr hdr hcr hr
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hadd hsm1 hsm2 hsm3 ⊢
    rw [hadd, hsm1, hsm2, hsm3, hmr, hdr, hcr, one_mul]
    exact pointChargeSurface_satisfies_constraint k R hr.1
  have hm_nonconst : ∀ α : ℝ, m ≠ α • c := by
    intro α hEq
    have hval : hm_lp.toLp monopolePotential = α • hc_lp.toLp constPotential :=
      congrArg Subtype.val hEq
    have hae_m : ∀ᵐ r ∂μΩ, monopolePotential r = α := by
      have h_eq_fn : (hm_lp.toLp monopolePotential : Vec3 → ℝ) =ᵐ[μΩ]
          ((α • hc_lp.toLp constPotential : Lp ℝ 2 μΩ) : Vec3 → ℝ) := by
        rw [hval]
      filter_upwards [hm_lp.coeFn_toLp, h_eq_fn,
        Lp.coeFn_smul α (hc_lp.toLp constPotential), hc_lp.coeFn_toLp] with r h1 h2 h3 h4
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      rw [constPotential_apply] at h4
      rw [← h1, h2, h3, h4, mul_one]
    have h_bad : MeasurableSet {r : Vec3 | monopolePotential r ≠ α} :=
      (measurableSet_eq_fun measurable_monopolePotential measurable_const).compl
    have h_zero_μ : μΩ {r : Vec3 | monopolePotential r ≠ α} = 0 := by
      rwa [ae_iff] at hae_m
    have h_zero_ν : ν (γ ⁻¹' ({r : Vec3 | monopolePotential r ≠ α} ∩ Ω)) = 0 := by
      rw [Measure.restrict_apply h_bad] at h_zero_μ
      rwa [Measure.map_apply hγ_meas (h_bad.inter h_Ω_meas)] at h_zero_μ
    have h_ae_I : ∀ᵐ t ∂ν, monopolePotential (γ t) = α := by
      have h_sub : {t : ℝ | ¬(monopolePotential (γ t) = α)} ∩ I ⊆
          γ ⁻¹' ({r : Vec3 | monopolePotential r ≠ α} ∩ Ω) := by
        intro t ⟨hne, ht⟩
        exact ⟨hne, hγ_mem t ht⟩
      rw [ae_iff]
      have h1 : ν {t : ℝ | ¬(monopolePotential (γ t) = α)} =
          ν ({t : ℝ | ¬(monopolePotential (γ t) = α)} ∩ I) := by
        dsimp only [ν]
        rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc,
          inter_assoc, inter_self]
      rw [h1]
      exact measure_mono_null h_sub h_zero_ν
    have h_sub1 : (0 : ENNReal) < volume (Icc (1 / 4 : ℝ) (3 / 8)) := by
      simp [Real.volume_Icc]
      norm_num
    have h_sub2 : (0 : ENNReal) < volume (Icc (5 / 8 : ℝ) (3 / 4)) := by
      simp [Real.volume_Icc]
      norm_num
    have h_exists1 : ∃ t₁ ∈ Icc (1 / 4 : ℝ) (3 / 8), monopolePotential (γ t₁) = α := by
      by_contra hnone
      push Not at hnone
      have hsub : Icc (1 / 4 : ℝ) (3 / 8) ⊆ {t : ℝ | ¬(monopolePotential (γ t) = α)} := hnone
      have h_le : volume (Icc (1 / 4 : ℝ) (3 / 8)) ≤
          ν {t : ℝ | ¬(monopolePotential (γ t) = α)} := by
        have hI1 : Icc (1 / 4 : ℝ) (3 / 8) ⊆ I :=
          fun t ht ↦ ⟨ht.1, le_trans ht.2 (by norm_num)⟩
        calc
          volume (Icc (1 / 4 : ℝ) (3 / 8)) = ν (Icc (1 / 4 : ℝ) (3 / 8)) := by
            dsimp only [ν]
            rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 hI1]
          _ ≤ ν {t : ℝ | ¬(monopolePotential (γ t) = α)} := measure_mono hsub
      rw [ae_iff] at h_ae_I
      rw [h_ae_I] at h_le
      exact not_lt_of_ge h_le h_sub1
    have h_exists2 : ∃ t₂ ∈ Icc (5 / 8 : ℝ) (3 / 4), monopolePotential (γ t₂) = α := by
      by_contra hnone
      push Not at hnone
      have hsub : Icc (5 / 8 : ℝ) (3 / 4) ⊆ {t : ℝ | ¬(monopolePotential (γ t) = α)} := hnone
      have h_le : volume (Icc (5 / 8 : ℝ) (3 / 4)) ≤
          ν {t : ℝ | ¬(monopolePotential (γ t) = α)} := by
        have hI2 : Icc (5 / 8 : ℝ) (3 / 4) ⊆ I :=
          fun t ht ↦ ⟨le_trans (by norm_num) ht.1, ht.2⟩
        calc
          volume (Icc (5 / 8 : ℝ) (3 / 4)) = ν (Icc (5 / 8 : ℝ) (3 / 4)) := by
            dsimp only [ν]
            rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 hI2]
          _ ≤ ν {t : ℝ | ¬(monopolePotential (γ t) = α)} := measure_mono hsub
      rw [ae_iff] at h_ae_I
      rw [h_ae_I] at h_le
      exact not_lt_of_ge h_le h_sub2
    rcases h_exists1 with ⟨t₁, ht₁, hm₁⟩
    rcases h_exists2 with ⟨t₂, ht₂, hm₂⟩
    have ht₁_I : t₁ ∈ I := ⟨ht₁.1, le_trans ht₁.2 (by norm_num)⟩
    have ht₂_I : t₂ ∈ I := ⟨le_trans (by norm_num) ht₂.1, ht₂.2⟩
    have hlt_t : t₁ < t₂ := lt_of_le_of_lt ht₁.2 (lt_of_lt_of_le (by norm_num) ht₂.1)
    have hrad_lt : pointChargeRadius k R t₁ < pointChargeRadius k R t₂ :=
      pointChargeRadius_strictMono hk₀ hk₁ hR
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht₁_I.1)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht₂_I.1) hlt_t
    have hrad_eq : pointChargeRadius k R t₁ = pointChargeRadius k R t₂ := by
      have h1 : monopolePotential (γ t₁) = monopolePotential (γ t₂) := hm₁.trans hm₂.symm
      rw [monopolePotential_def, monopolePotential_def, hγ_rad t₁ ht₁_I, hγ_rad t₂ ht₂_I,
        one_div, one_div, inv_inj] at h1
      exact h1
    exact ne_of_lt hrad_lt hrad_eq
  exact ⟨hc_ne, hk₁_pos, hk₂_pos, h_constr, hm_nonconst,
    pointChargeForceZ_pos hSymm hS hc_ne hk₁_pos hk₂_pos h_constr hm_nonconst⟩

/-! ### 3. Infinite-Dimensional Non-Surjective Operator Witness on $\ell^2(\mathbb{N})$ -/

/-- Compact-like diagonal operator $(S x)_n = x_n / (n + 1)$ on the infinite-dimensional Hilbert
space $\ell^2(\mathbb{N}) = \mathrm{lp}(\mathbb{N} \mapsto \mathbb{R}, 2)$. -/
private noncomputable def diagShrinkOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x :=
    ⟨fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * x n, by
      change Memℓp (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * x n) 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) |>.1 x.2).of_nonneg_of_le
        (fun _ ↦ by positivity) (fun n ↦ ?_)
      have h_le : ‖(1 / ((n : ℝ) + 1)) * x n‖ ≤ ‖x n‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        calc
          1 / ((n : ℝ) + 1) * ‖x n‖ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖x n‖ := one_mul _
      simpa using Real.rpow_le_rpow (norm_nonneg _) h_le (by norm_num : (0 : ℝ) ≤ 2)⟩
  map_add' x y := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' a x := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma diagShrinkOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagShrinkOp x n = (1 / ((n : ℝ) + 1)) * x n := rfl

private lemma diagShrinkOp_isSymmetric : diagShrinkOp.IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  simp only [diagShrinkOp_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma diagShrinkOp_isPosDef : IsPosDef diagShrinkOp := by
  rw [isPosDef_iff]
  intro x hx
  rw [lp.inner_eq_tsum]
  have hne : ∃ n : ℕ, x n ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext n
    exact h n
  rcases hne with ⟨n₀, hn₀⟩
  have hsum : Summable (fun n : ℕ ↦ ⟪x n, diagShrinkOp x n⟫) :=
    lp.summable_inner (𝕜 := ℝ) x (diagShrinkOp x)
  have hnonneg : ∀ n : ℕ, 0 ≤ ⟪x n, diagShrinkOp x n⟫ := by
    intro n
    simp only [diagShrinkOp_apply, RCLike.inner_apply, conj_trivial]
    have : 1 / ((n : ℝ) + 1) * x n * x n = (1 / ((n : ℝ) + 1)) * (x n) ^ 2 := by ring
    rw [this]
    positivity
  have hpos₀ : 0 < ⟪x n₀, diagShrinkOp x n₀⟫ := by
    simp only [diagShrinkOp_apply, RCLike.inner_apply, conj_trivial]
    have : 1 / ((n₀ : ℝ) + 1) * x n₀ * x n₀ = (1 / ((n₀ : ℝ) + 1)) * (x n₀) ^ 2 := by ring
    rw [this]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero hn₀)
  exact lt_of_lt_of_le hpos₀ (hsum.le_tsum n₀ (fun n _ ↦ hnonneg n))

private lemma diagShrinkOp_not_surjective : ¬Function.Surjective diagShrinkOp := by
  intro hsurj
  have hy_mem : Memℓp (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
      have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
        (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
      have h3 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) 1).2 h2
      refine h3.congr (fun n ↦ ?_)
      simp [one_div]
    refine h1.congr (fun n ↦ ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_pos hpos, inv_pow]
  rcases hsurj ⟨fun n ↦ 1 / ((n : ℝ) + 1), hy_mem⟩ with ⟨x, hx⟩
  have hx1 : ∀ n : ℕ, x n = 1 := by
    intro n
    have hn := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v n) hx
    change (1 / ((n : ℝ) + 1)) * x n = 1 / ((n : ℝ) + 1) at hn
    have hpos : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (by simpa using hn)
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1 x.2
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine hsum.congr (fun n ↦ ?_)
    simp [hx1 n]
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    hconst.tendsto_atTop_zero
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h10

/-- Infinite-dimensional non-surjective Hilbert-space witness (`Section II.B`, `app:Invertibility`):
on $\ell^2(\mathbb{N})$, the symmetric positive-definite diagonal operator $(S x)_n = x_n/(n+1)$
is genuinely **not surjective** (`validPotentials S ≠ ⊤`), yet for every $k \in (0, 1)$ and $R > 0$
the subspace `validPotentials S` contains nonzero potentials $c, m, d$ realizing the point-charge
constraint $(k R) m + ((1 - k) R^2) d = c$ with strictly positive repulsive force $F_z > 0$. -/
theorem infdim_nonsurjective_joint_nonvacuity {k R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    let F := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (S : F →ₗ[ℝ] F) (_hSymm : S.IsSymmetric) (hS : IsPosDef S),
      ¬Function.Surjective S ∧
      ∃ (c m d : validPotentials S),
        c ≠ 0 ∧ 0 < k * R ∧ 0 < (1 - k) * R ^ 2 ∧
        (k * R) • m + ((1 - k) * R ^ 2) • d = (1 : ℝ) • c ∧
        (∀ α : ℝ, m ≠ α • c) ∧
        0 < pointChargeForceZ S hS c m d := by
  rcases pointChargeSurface_monopole_nonconstant hk₀ hk₁ hR with ⟨r₁, hr₁, r₂, hr₂, hm_ne⟩
  refine ⟨diagShrinkOp, diagShrinkOp_isSymmetric, diagShrinkOp_isPosDef,
    diagShrinkOp_not_surjective, ?_⟩
  have h_fin2 : ∀ a b : ℝ, Memℓp (fun n : ℕ ↦ if n = 0 then a else if n = 1 then b else 0) 2 := by
    intro a b
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine summable_of_ne_finset_zero (s := {0, 1}) ?_
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]
  have h_in_range : ∀ a b : ℝ,
      (⟨fun n : ℕ ↦ if n = 0 then a else if n = 1 then b else 0, h_fin2 a b⟩ :
        lp (fun _ : ℕ ↦ ℝ) 2) ∈ validPotentials diagShrinkOp := by
    intro a b
    rw [mem_validPotentials_iff]
    refine ⟨⟨fun n ↦ if n = 0 then a else if n = 1 then 2 * b else 0, h_fin2 a (2 * b)⟩, ?_⟩
    ext n
    rcases n with _ | _ | n
    · simp [diagShrinkOp_apply]
    · simp [diagShrinkOp_apply]
      ring
    · simp [diagShrinkOp_apply]
  let c : validPotentials diagShrinkOp :=
    ⟨⟨fun n ↦ if n = 0 then constPotential r₁ else if n = 1 then constPotential r₂ else 0,
      h_fin2 _ _⟩, h_in_range _ _⟩
  let m : validPotentials diagShrinkOp :=
    ⟨⟨fun n ↦ if n = 0 then monopolePotential r₁ else if n = 1 then monopolePotential r₂ else 0,
      h_fin2 _ _⟩, h_in_range _ _⟩
  let d : validPotentials diagShrinkOp :=
    ⟨⟨fun n ↦ if n = 0 then dipolePotential r₁ else if n = 1 then dipolePotential r₂ else 0,
      h_fin2 _ _⟩, h_in_range _ _⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : validPotentials diagShrinkOp ↦ (v : lp (fun _ : ℕ ↦ ℝ) 2) 0) h0
    simp [c] at h1
  have hk₁_pos : 0 < k * R := mul_pos hk₀ hR
  have hk₂_pos : 0 < (1 - k) * R ^ 2 := mul_pos (sub_pos.2 hk₁) (sq_pos_of_pos hR)
  have h_constr : (k * R) • m + ((1 - k) * R ^ 2) • d = (1 : ℝ) • c := by
    apply Subtype.ext
    ext n
    rcases n with _ | _ | n
    · change (k * R) * monopolePotential r₁ + ((1 - k) * R ^ 2) * dipolePotential r₁ =
        1 * constPotential r₁
      rw [one_mul]
      exact pointChargeSurface_satisfies_constraint k R hr₁
    · change (k * R) * monopolePotential r₂ + ((1 - k) * R ^ 2) * dipolePotential r₂ =
        1 * constPotential r₂
      rw [one_mul]
      exact pointChargeSurface_satisfies_constraint k R hr₂
    · change (k * R) * 0 + ((1 - k) * R ^ 2) * 0 = 1 * 0
      ring
  have hm_nonconst : ∀ α : ℝ, m ≠ α • c := by
    intro α hEq
    have h0 := congrArg (fun v : validPotentials diagShrinkOp ↦ (v : lp (fun _ : ℕ ↦ ℝ) 2) 0) hEq
    have h1 := congrArg (fun v : validPotentials diagShrinkOp ↦ (v : lp (fun _ : ℕ ↦ ℝ) 2) 1) hEq
    change monopolePotential r₁ = α * constPotential r₁ at h0
    change monopolePotential r₂ = α * constPotential r₂ at h1
    rw [constPotential_apply] at h0 h1
    exact hm_ne (h0.trans h1.symm)
  exact ⟨c, m, d, hc_ne, hk₁_pos, hk₂_pos, h_constr, hm_nonconst,
    pointChargeForceZ_pos diagShrinkOp_isSymmetric diagShrinkOp_isPosDef hc_ne hk₁_pos hk₂_pos
      h_constr hm_nonconst⟩

/-! ### 4. Joint Non-Vacuity of Appendix B ($R^{-2}$) & Casimir ($R^{-4}$) Dilation Scaling -/

private noncomputable def dilationScaleEquiv {R : ℝ} (hR : 0 < R) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := R • x
  map_add' x y := smul_add R x y
  map_smul' a x := smul_comm R a x
  invFun x := R⁻¹ • x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hR)]
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hR)]

private lemma dilationScaleEquiv_inner {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪dilationScaleEquiv hR x, dilationScaleEquiv hR y⟫ = R ^ 2 * ⟪x, y⟫ := by
  change ⟪R • x, R • y⟫ = R ^ 2 * ⟪x, y⟫
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

private lemma scaledTwoPointCoulombOp_isSymmetric (K R : ℝ) :
    (R • twoPointCoulombOp K).IsSymmetric := by
  intro x y
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [twoPointCoulombOp_isSymmetric K x y]

private lemma scaledTwoPointCoulombOp_isPosDef {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    IsPosDef (R • twoPointCoulombOp K) := by
  rw [isPosDef_iff]
  intro x hx
  simp only [LinearMap.smul_apply, inner_smul_right]
  exact mul_pos hR ((twoPointCoulombOp_isPosDef hK).apply hx)

private lemma scaledTwoPointCoulombOp_dilate (K : ℝ) {R : ℝ} (hR : 0 < R)
    (σ : EuclideanSpace ℝ (Fin 2)) :
    (R • twoPointCoulombOp K) (dilationScaleEquiv hR σ) =
      R • dilationScaleEquiv hR (twoPointCoulombOp K σ) := by
  change R • twoPointCoulombOp K (R • σ) = R • (R • twoPointCoulombOp K σ)
  rw [map_smul]

/-- Joint non-vacuity of `pointChargeForceZ_scale_dependence` (`app:Scale-Dependence-Fz`):
for every $k \in (0, 1)$ and $R > 0$, the dilated regularized Coulomb operator on two distinct
surface points of `pointChargeSurface k R = R • pointChargeSurface k 1` satisfies all dilation
scaling hypotheses ($\langle \Phi x, \Phi y \rangle = R^2 \langle x, y \rangle$,
$S(\Phi \sigma) = R \Phi(S_0 \sigma)$, $m = R^{-1} \Phi m_0$, $d = R^{-2} \Phi d_0$) and yields
the exact $R^{-2}$ force scaling law with strictly positive repulsive force. -/
theorem concrete_dilation_scaling_joint_nonvacuity {k R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    let F₀ := EuclideanSpace ℝ (Fin 2)
    let F := EuclideanSpace ℝ (Fin 2)
    ∃ (S₀ : F₀ →ₗ[ℝ] F₀) (S : F →ₗ[ℝ] F)
      (_hSymm : S.IsSymmetric) (hS₀ : IsPosDef S₀) (hS : IsPosDef S)
      (Φ : F₀ ≃ₗ[ℝ] F),
      (∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫) ∧
      (∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ)) ∧
      ∃ (c₀ m₀ d₀ : validPotentials S₀) (c m d : validPotentials S),
        c₀ ≠ 0 ∧
        (c : F) = Φ (c₀ : F₀) ∧
        (m : F) = R⁻¹ • Φ (m₀ : F₀) ∧
        (d : F) = (R ^ 2)⁻¹ • Φ (d₀ : F₀) ∧
        k • m₀ + (1 - k) • d₀ = c₀ ∧
        0 < pointChargeForceZ S hS c m d ∧
        pointChargeForceZ S hS c m d =
          -(R ^ 2)⁻¹ * (k / (1 - k)) * ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫ := by
  rcases pointChargeSurface_monopole_nonconstant hk₀ hk₁ zero_lt_one with
    ⟨u₁, hu₁, u₂, hu₂, hm₀_ne⟩
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    subst h
    exact hm₀_ne rfl
  have hK₀ : 0 < coulombKernel u₁ u₂ := coulombKernel_pos hu_ne
  set F₀ := EuclideanSpace ℝ (Fin 2)
  set K := coulombKernel u₁ u₂
  set S₀ : F₀ →ₗ[ℝ] F₀ := twoPointCoulombOp K
  set S : F₀ →ₗ[ℝ] F₀ := R • S₀
  have hS₀_symm : S₀.IsSymmetric := twoPointCoulombOp_isSymmetric K
  have hS₀ : IsPosDef S₀ := twoPointCoulombOp_isPosDef hK₀
  have hSymm : S.IsSymmetric := scaledTwoPointCoulombOp_isSymmetric K R
  have hS : IsPosDef S := scaledTwoPointCoulombOp_isPosDef hK₀ hR
  let Φ : F₀ ≃ₗ[ℝ] F₀ := dilationScaleEquiv hR
  have hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫ := dilationScaleEquiv_inner hR
  have hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ) := scaledTwoPointCoulombOp_dilate K hR
  let c₀v : F₀ := WithLp.toLp 2 ![constPotential u₁, constPotential u₂]
  let m₀v : F₀ := WithLp.toLp 2 ![monopolePotential u₁, monopolePotential u₂]
  let d₀v : F₀ := WithLp.toLp 2 ![dipolePotential u₁, dipolePotential u₂]
  let c₀ : validPotentials S₀ := ⟨c₀v, mem_validPotentials_twoPointCoulombOp hK₀ c₀v⟩
  let m₀ : validPotentials S₀ := ⟨m₀v, mem_validPotentials_twoPointCoulombOp hK₀ m₀v⟩
  let d₀ : validPotentials S₀ := ⟨d₀v, mem_validPotentials_twoPointCoulombOp hK₀ d₀v⟩
  let c : validPotentials S := dilateValidPotential Φ hR hΦ_S c₀
  let m : validPotentials S := R⁻¹ • dilateValidPotential Φ hR hΦ_S m₀
  let d : validPotentials S := (R ^ 2)⁻¹ • dilateValidPotential Φ hR hΦ_S d₀
  have hc_eq : (c : F₀) = Φ (c₀ : F₀) := dilateValidPotential_coe Φ hR hΦ_S c₀
  have hm_eq : (m : F₀) = R⁻¹ • Φ (m₀ : F₀) := by
    simp only [m, Submodule.coe_smul, dilateValidPotential_coe]
  have hd_eq : (d : F₀) = (R ^ 2)⁻¹ • Φ (d₀ : F₀) := by
    simp only [d, Submodule.coe_smul, dilateValidPotential_coe]
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have h1 : (c₀ : F₀) 0 = 0 := by simp [h0]
    have h2 : (c₀ : F₀) 0 = 1 := by simp [c₀, c₀v]
    linarith
  have h_constr₀ : k • m₀ + (1 - k) • d₀ = c₀ := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change k * monopolePotential u₁ + (1 - k) * dipolePotential u₁ = constPotential u₁
      simpa using pointChargeSurface_satisfies_constraint k 1 hu₁
    · change k * monopolePotential u₂ + (1 - k) * dipolePotential u₂ = constPotential u₂
      simpa using pointChargeSurface_satisfies_constraint k 1 hu₂
  have hm₀_nonconst : ∀ α : ℝ, m₀ ≠ α • c₀ := by
    intro α hEq
    have hval := congrArg Subtype.val hEq
    have h0 : monopolePotential u₁ = α * constPotential u₁ := congrArg (fun v : F₀ ↦ v 0) hval
    have h1 : monopolePotential u₂ = α * constPotential u₂ := congrArg (fun v : F₀ ↦ v 1) hval
    rw [constPotential_apply] at h0 h1
    exact hm₀_ne (h0.trans h1.symm)
  have hscale :=
    pointChargeForceZ_scale_dependence hSymm hS₀ hS Φ hR hk₀ hk₁ hΦ_inner hΦ_S hc₀_ne
      hc_eq hm_eq hd_eq h_constr₀
  have hF_pos : 0 < pointChargeForceZ S hS c m d := by
    rw [hscale.1]
    have hm₀_neg : ⟪(m₀ : F₀), inducedChargeOp S₀ hS₀ c₀ m₀⟫ < 0 :=
      (inner_inducedChargeOp_self_neg_iff hS₀_symm hS₀ hc₀_ne m₀).2 hm₀_nonconst
    have hcoeff_neg : -(R ^ 2)⁻¹ * (k / (1 - k)) < 0 := by
      have h1k : 0 < 1 - k := sub_pos.2 hk₁
      have hpos : 0 < (R ^ 2)⁻¹ * (k / (1 - k)) := by positivity
      linarith
    exact mul_pos_of_neg_of_neg hcoeff_neg hm₀_neg
  exact ⟨S₀, S, hSymm, hS₀, hS, Φ, hΦ_inner, hΦ_S, c₀, m₀, d₀, c, m, d, hc₀_ne,
    hc_eq, hm_eq, hd_eq, h_constr₀, hF_pos, hscale.1⟩

/-- Joint non-vacuity of `dipoleForceZ_scale_dependence` (`Conductor-Repulsion.tex:258`):
for every $k \in (0, 1)$ and $R > 0$, the dilated regularized Coulomb operator on two distinct
surface points of `dipoleSurface k R = R • dipoleSurface k 1` satisfies all dilation scaling
hypotheses ($\langle \Phi x, \Phi y \rangle = R^2 \langle x, y \rangle$,
$S(\Phi \sigma) = R \Phi(S_0 \sigma)$, $c = \Phi c_0$, $d = R^{-2} \Phi d_0$,
$q = R^{-3} \Phi q_0$, $k d_0 + (1 - k) q_0 = c_0$) and yields the exact $R^{-4}$ Casimir force
scaling law with strictly positive repulsive force. -/
theorem concrete_dipole_dilation_scaling_joint_nonvacuity {k R : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hR : 0 < R) :
    let F₀ := EuclideanSpace ℝ (Fin 2)
    let F := EuclideanSpace ℝ (Fin 2)
    ∃ (S₀ : F₀ →ₗ[ℝ] F₀) (S : F →ₗ[ℝ] F)
      (_hSymm : S.IsSymmetric) (hS₀ : IsPosDef S₀) (hS : IsPosDef S)
      (Φ : F₀ ≃ₗ[ℝ] F),
      (∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫) ∧
      (∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ)) ∧
      ∃ (c₀ d₀ q₀ : validPotentials S₀) (c d q : validPotentials S),
        c₀ ≠ 0 ∧
        (c : F) = Φ (c₀ : F₀) ∧
        (d : F) = (R ^ 2)⁻¹ • Φ (d₀ : F₀) ∧
        (q : F) = (R ^ 3)⁻¹ • Φ (q₀ : F₀) ∧
        k • d₀ + (1 - k) • q₀ = c₀ ∧
        0 < dipoleForceZ S hS c d q ∧
        dipoleForceZ S hS c d q =
          -2 * (R ^ 4)⁻¹ * (k / (1 - k)) * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ := by
  rcases dipoleSurface_dipole_nonconstant hk₀ hk₁ zero_lt_one with
    ⟨u₁, hu₁, u₂, hu₂, hd₀_ne⟩
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    subst h
    exact hd₀_ne rfl
  have hK₀ : 0 < coulombKernel u₁ u₂ := coulombKernel_pos hu_ne
  set F₀ := EuclideanSpace ℝ (Fin 2)
  set K := coulombKernel u₁ u₂
  set S₀ : F₀ →ₗ[ℝ] F₀ := twoPointCoulombOp K
  set S : F₀ →ₗ[ℝ] F₀ := R • S₀
  have hS₀_symm : S₀.IsSymmetric := twoPointCoulombOp_isSymmetric K
  have hS₀ : IsPosDef S₀ := twoPointCoulombOp_isPosDef hK₀
  have hSymm : S.IsSymmetric := scaledTwoPointCoulombOp_isSymmetric K R
  have hS : IsPosDef S := scaledTwoPointCoulombOp_isPosDef hK₀ hR
  let Φ : F₀ ≃ₗ[ℝ] F₀ := dilationScaleEquiv hR
  have hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫ := dilationScaleEquiv_inner hR
  have hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ) := scaledTwoPointCoulombOp_dilate K hR
  let c₀v : F₀ := WithLp.toLp 2 ![constPotential u₁, constPotential u₂]
  let d₀v : F₀ := WithLp.toLp 2 ![dipolePotential u₁, dipolePotential u₂]
  let q₀v : F₀ := WithLp.toLp 2 ![quadrupolePotential u₁, quadrupolePotential u₂]
  let c₀ : validPotentials S₀ := ⟨c₀v, mem_validPotentials_twoPointCoulombOp hK₀ c₀v⟩
  let d₀ : validPotentials S₀ := ⟨d₀v, mem_validPotentials_twoPointCoulombOp hK₀ d₀v⟩
  let q₀ : validPotentials S₀ := ⟨q₀v, mem_validPotentials_twoPointCoulombOp hK₀ q₀v⟩
  let c : validPotentials S := dilateValidPotential Φ hR hΦ_S c₀
  let d : validPotentials S := (R ^ 2)⁻¹ • dilateValidPotential Φ hR hΦ_S d₀
  let q : validPotentials S := (R ^ 3)⁻¹ • dilateValidPotential Φ hR hΦ_S q₀
  have hc_eq : (c : F₀) = Φ (c₀ : F₀) := dilateValidPotential_coe Φ hR hΦ_S c₀
  have hd_eq : (d : F₀) = (R ^ 2)⁻¹ • Φ (d₀ : F₀) := by
    simp only [d, Submodule.coe_smul, dilateValidPotential_coe]
  have hq_eq : (q : F₀) = (R ^ 3)⁻¹ • Φ (q₀ : F₀) := by
    simp only [q, Submodule.coe_smul, dilateValidPotential_coe]
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have h1 : (c₀ : F₀) 0 = 0 := by simp [h0]
    have h2 : (c₀ : F₀) 0 = 1 := by simp [c₀, c₀v]
    linarith
  have h_constr₀ : k • d₀ + (1 - k) • q₀ = c₀ := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change k * dipolePotential u₁ + (1 - k) * quadrupolePotential u₁ = constPotential u₁
      simpa using dipoleSurface_satisfies_constraint k 1 hu₁
    · change k * dipolePotential u₂ + (1 - k) * quadrupolePotential u₂ = constPotential u₂
      simpa using dipoleSurface_satisfies_constraint k 1 hu₂
  have hd₀_nonconst : ∀ α : ℝ, d₀ ≠ α • c₀ := by
    intro α hEq
    have hval := congrArg Subtype.val hEq
    have h0 : dipolePotential u₁ = α * constPotential u₁ := congrArg (fun v : F₀ ↦ v 0) hval
    have h1 : dipolePotential u₂ = α * constPotential u₂ := congrArg (fun v : F₀ ↦ v 1) hval
    rw [constPotential_apply] at h0 h1
    exact hd₀_ne (h0.trans h1.symm)
  have hscale :=
    dipoleForceZ_scale_dependence hSymm hS₀ hS Φ hR hk₀ hk₁ hΦ_inner hΦ_S hc₀_ne
      hc_eq hd_eq hq_eq h_constr₀
  have hF_pos : 0 < dipoleForceZ S hS c d q := by
    rw [hscale.1]
    have hd₀_neg : ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ < 0 :=
      (inner_inducedChargeOp_self_neg_iff hS₀_symm hS₀ hc₀_ne d₀).2 hd₀_nonconst
    have hcoeff_neg : -2 * (R ^ 4)⁻¹ * (k / (1 - k)) < 0 := by
      have h1k : 0 < 1 - k := sub_pos.2 hk₁
      have hpos : 0 < 2 * (R ^ 4)⁻¹ * (k / (1 - k)) := by positivity
      linarith
    exact mul_pos_of_neg_of_neg hcoeff_neg hd₀_neg
  exact ⟨S₀, S, hSymm, hS₀, hS, Φ, hΦ_inner, hΦ_S, c₀, d₀, q₀, c, d, q, hc₀_ne,
    hc_eq, hd_eq, hq_eq, h_constr₀, hF_pos, hscale.1⟩

end Papers.arxiv_2308_11697
