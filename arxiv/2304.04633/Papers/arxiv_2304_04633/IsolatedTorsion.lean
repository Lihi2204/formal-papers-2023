module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2304_04633.ConstitutiveTheory

/-!
# Isolated Torsion: Kinematics and Stress Relaxation (Sections 5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of Rajagopal and Rodriguez (`arXiv:2304.04633v1`):

* **Section 5.1** (`eq:quadenergy`–`eq:quasistatic`): isolated-torsion director frame
  $\mathbf{d}_1 = \cos\phi\,\mathbf{e}_1 + \sin\phi\,\mathbf{e}_2$,
  $\mathbf{d}_2 = \mathbf{d}_3 \times \mathbf{d}_1$, $\mathbf{d}_3 = \mathbf{e}_3$, axial twist
  $u_3 = u = \partial_s \phi$, angular momentum / inertia tensor reduction, quadratic energy
  gradients (`eq:quadenergy`) for diagonal constitutive/viscosity matrices, dimensionless PDE
  rescaling (`eq:phieq`, `eq:upeq`, `eq:upequniform`), and reduction to the quasi-static
  homogeneous system (`eq:quasistatic`, `eq:twist`–`eq:nattwist`).
* **Section 5.2** (`eq:apptorsion`–`eq:stressrelax`): Duhamel solution for the natural twist
  $u_d(t)$ and applied torsion $m(t)$ under a prescribed twist history $u(t)$, distributional
  limit for a step twist history $u(\tau) = u_0 H(\tau)$ yielding the Dirac stress impulse
  $\mu u_0 \delta(t)$ plus monotonically decaying viscoelastic relaxation from $\alpha u_0$ to
  $\frac{\alpha\alpha_d}{\alpha + \alpha_d} u_0$ (persisting when $\mu = 0$), together with an
  explicit $C^1$ step-regularizing witness.

## Main declarations

* `torsionRotation`, `rotAxialDeriv_torsionRotation`, `torsionAngle_of_twist`,
  `isolatedTorsion_kinematics`, `isolatedTorsion_quadEnergy_grad`,
  `isolatedTorsion_dimensionless_reduction`: Section 5.1 kinematics, constitutive/inertia
  reductions, and dimensionless PDE/ODE reduction.
* `relaxationNatTwist`, `relaxationAppliedTorsion`, `hasDerivAt_relaxationNatTwist`,
  `stepRelaxation_limit_and_distribution`, `stepRelaxation_approx_exists`,
  `stressRelaxation_asymptotic_and_monotone`: Section 5.2 stress relaxation, distributional
  step-twist limit, and $C^1$ witness.

## Source correspondence

* Section 5.1 (`eq:quadenergy`–`eq:quasistatic`): `torsionRotation`,
  `director_torsionRotation_zero`, `director_torsionRotation_one`, `director_torsionRotation_two`,
  `rotAxialDeriv_torsionRotation`, `torsionAngle_of_twist`, `isolatedTorsion_kinematics`,
  `isolatedTorsion_quadEnergy_grad`, `isolatedTorsion_dimensionless_reduction`.
* Section 5.2 (`eq:twist`–`eq:stressrelax`): `relaxationNatTwist`, `relaxationAppliedTorsion`,
  `relaxationAppliedTorsion_eq`, `relaxationAppliedTorsion_zero_of_le_zero`,
  `hasDerivAt_relaxationNatTwist`, `stepRelaxation_limit_and_distribution`,
  `stepRelaxation_approx_exists`, `stressRelaxation_asymptotic_and_monotone`.
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix Filter Topology MeasureTheory intervalIntegral

/-! ### Isolated torsion kinematics and dimensionless reduction (Section 5.1) -/

/-- Planar rotation matrix about `e_3` by angle `φ`. -/
noncomputable def torsionMat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cos φ, -Real.sin φ, 0],
    ![Real.sin φ,  Real.cos φ, 0],
    ![0,           0,          1]]

/-- Proper rotation `R(φ) ∈ SO(3)` for isolated torsion by angle `φ` about `e_3`. -/
noncomputable def torsionRotation (φ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨torsionMat φ, by
    have horth : torsionMat φ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff']
      change (torsionMat φ)ᵀ * torsionMat φ = 1
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [torsionMat, Matrix.transpose] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]
    refine ⟨horth, ?_⟩
    change (torsionMat φ).det = 1
    rw [Matrix.det_fin_three]
    simp [torsionMat]
    nlinarith [Real.sin_sq_add_cos_sq φ]⟩

/-- Equation `(5.4)`: `d_1 = cos φ e_1 + sin φ e_2`. -/
@[simp]
theorem director_torsionRotation_zero (φ : ℝ) :
    director (torsionRotation φ) 0 = ![Real.cos φ, Real.sin φ, 0] := by
  ext i
  fin_cases i <;>
    simp [director_def, torsionRotation, torsionMat, Matrix.mulVec, dotProduct]

/-- Equation `(5.4)`: `d_2 = d_3 × d_1 = -sin φ e_1 + cos φ e_2`. -/
@[simp]
theorem director_torsionRotation_one (φ : ℝ) :
    director (torsionRotation φ) 1 = ![-Real.sin φ, Real.cos φ, 0] := by
  ext i
  fin_cases i <;>
    simp [director_def, torsionRotation, torsionMat, Matrix.mulVec, dotProduct]

/-- Equation `(5.3)`: `d_3 = e_3`. -/
@[simp]
theorem director_torsionRotation_two (φ : ℝ) :
    director (torsionRotation φ) 2 = stdBasis 2 := by
  ext i
  fin_cases i <;>
    simp [director_def, torsionRotation, torsionMat, Matrix.mulVec, dotProduct]

/-- Equation `(5.2)`: for a twist angle profile `φ(s)` with `∂_s φ(s) = u`, the Darboux vector
of `torsionRotation (φ s)` is `u e_3 = ![0, 0, u]`. -/
theorem rotAxialDeriv_torsionRotation {φ : ℝ → ℝ} {u s : ℝ} (hφ : HasDerivAt φ u s) :
    ∃ dR : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun x ↦ (torsionRotation (φ x)).1) dR s ∧
      rotAxialDeriv (torsionRotation (φ s)) dR = ![0, 0, u] := by
  let dR : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![-Real.sin (φ s) * u, -Real.cos (φ s) * u, 0],
      ![ Real.cos (φ s) * u, -Real.sin (φ s) * u, 0],
      ![0, 0, 0]]
  have hcos : HasDerivAt (fun x ↦ Real.cos (φ x)) (-Real.sin (φ s) * u) s :=
    (Real.hasDerivAt_cos (φ s)).comp s hφ
  have hsin : HasDerivAt (fun x ↦ Real.sin (φ x)) (Real.cos (φ s) * u) s :=
    (Real.hasDerivAt_sin (φ s)).comp s hφ
  have hneg_sin : HasDerivAt (fun x ↦ -Real.sin (φ x)) (-Real.cos (φ s) * u) s := by
    convert hsin.const_mul (-1 : ℝ) using 1 <;> [ext x; skip] <;> ring
  have hdR : HasDerivAt (fun x ↦ (torsionRotation (φ x)).1) dR s := by
    change HasDerivAt (fun x (i j : Fin 3) ↦ (torsionRotation (φ x)).1 i j) dR s
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [torsionRotation, torsionMat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · exact hcos
    · exact hneg_sin
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hsin
    · exact hcos
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s (1 : ℝ)
  refine ⟨dR, hdR, ?_⟩
  ext k
  fin_cases k
  · simp only [rotAxialDeriv_def, axialVector_def, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    simp [torsionRotation, torsionMat, dR]
  · simp only [rotAxialDeriv_def, axialVector_def, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    simp [torsionRotation, torsionMat, dR]
  · simp only [rotAxialDeriv_def, axialVector_def, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    simp [torsionRotation, torsionMat, dR]
    linear_combination u * Real.sin_sq_add_cos_sq (φ s)

/-- Equation `(5.6)`: twist angle `φ(s) = ∫_0^s u(σ) dσ` satisfies `φ(0) = 0` and
`∂_s φ(s) = u(s)`. -/
theorem torsionAngle_of_twist {u : ℝ → ℝ} (hu : Continuous u) (s : ℝ) :
    (∫ σ in (0 : ℝ)..(0 : ℝ), u σ) = 0 ∧
    HasDerivAt (fun x ↦ ∫ σ in (0 : ℝ)..x, u σ) (u s) s :=
  ⟨intervalIntegral.integral_same,
   intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 s)
     (hu.stronglyMeasurableAtFilter volume (nhds s)) hu.continuousAt⟩

private lemma frameCoord_torsionRotation_e3 (φ a : ℝ) :
    frameCoord (torsionRotation φ) ![0, 0, a] = ![0, 0, a] := by
  ext i
  fin_cases i <;>
    simp [frameCoord_eq_transpose_mulVec, torsionRotation, torsionMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    simp [Matrix.transpose]

/-- Section 5.1 kinematics: for centerline `r(s, t) = r₀(t) + s • ![0, 0, 1]`, current rotation
`R(s, t) = torsionRotation (φ s t)`, natural rotation `R_d(s, t) = torsionRotation (φ_d s t)`,
and tangent fields `v = v_d = ![0, 0, 1]`:
* `∂_s r(s, t) = ![0, 0, 1] = director (R s t) 2`,
* `IsInextensible` and `IsUnshearable` hold with `elasticTangent = 0`,
* spatial and body-frame Darboux vectors equal `![0, 0, ∂_s φ]` and `![0, 0, ∂_s φ_d]`,
* spatial angular velocity equals `![0, 0, ∂_t φ]`, and
* `(ρ J) w = inertiaTensor I₁₁ I₂₂ (R s t) *ᵥ ![0, 0, ∂_t φ s t] =
  ![0, 0, (I₁₁ + I₂₂) * ∂_t φ s t]`. -/
theorem isolatedTorsion_kinematics (r₀ : ℝ → Fin 3 → ℝ)
    (φ φd ds_φ ds_φd dt_φ : ℝ → ℝ → ℝ) (I₁₁ I₂₂ : ℝ)
    (hφs : ∀ s t, HasDerivAt (fun σ ↦ φ σ t) (ds_φ s t) s)
    (hφds : ∀ s t, HasDerivAt (fun σ ↦ φd σ t) (ds_φd s t) s)
    (hφt : ∀ s t, HasDerivAt (fun τ ↦ φ s τ) (dt_φ s t) t) (s t : ℝ) :
    let r : ℝ → ℝ → Fin 3 → ℝ := fun σ τ ↦ r₀ τ + σ • ![0, 0, 1]
    let R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun σ τ ↦ torsionRotation (φ σ τ)
    let Rd : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun σ τ ↦ torsionRotation (φd σ τ)
    let v : Fin 3 → ℝ := ![0, 0, 1]
    HasDerivAt (fun σ ↦ r σ t) v s ∧
    v = director (R s t) 2 ∧
    IsInextensible v v ∧
    IsUnshearable v v (R s t) (Rd s t) ∧
    elasticTangent v v (R s t) (Rd s t) = 0 ∧
    (∃ dRs : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun σ ↦ (R σ t).1) dRs s ∧
      rotAxialDeriv (R s t) dRs = ![0, 0, ds_φ s t] ∧
      frameCoord (R s t) (rotAxialDeriv (R s t) dRs) = ![0, 0, ds_φ s t]) ∧
    (∃ dRds : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun σ ↦ (Rd σ t).1) dRds s ∧
      rotAxialDeriv (Rd s t) dRds = ![0, 0, ds_φd s t] ∧
      frameCoord (Rd s t) (rotAxialDeriv (Rd s t) dRds) = ![0, 0, ds_φd s t]) ∧
    (∃ dRt : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun τ ↦ (R s τ).1) dRt t ∧
      rotAxialDeriv (R s t) dRt = ![0, 0, dt_φ s t]) ∧
    inertiaTensor I₁₁ I₂₂ (R s t) *ᵥ ![0, 0, dt_φ s t] = ![0, 0, (I₁₁ + I₂₂) * dt_φ s t] := by
  intro r R Rd v
  have hr : HasDerivAt (fun σ ↦ r σ t) v s := by
    have h0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
    have h1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasDerivAt (fun σ ↦ r σ t 0) 0 s
      exact (hasDerivAt_const s (r₀ t 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun σ ↦ by
          dsimp only [r]; simp only [Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero])
    · change HasDerivAt (fun σ ↦ r σ t 1) 0 s
      exact (hasDerivAt_const s (r₀ t 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun σ ↦ by
          dsimp only [r]; simp only [Pi.add_apply, Pi.smul_apply, h1, smul_zero, add_zero])
    · change HasDerivAt (fun σ ↦ r σ t 2) 1 s
      exact ((hasDerivAt_id s).const_add (r₀ t 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun σ ↦ by
          dsimp only [r]; simp only [Pi.add_apply, Pi.smul_apply, h2, smul_eq_mul, mul_one, id_eq])
  have hv_dir : v = director (R s t) 2 := by
    rw [director_torsionRotation_two, stdBasis_two]
  have hfc_v : frameCoord (R s t) v = ![0, 0, 1] := frameCoord_torsionRotation_e3 _ 1
  have hfc_vd : frameCoord (Rd s t) v = ![0, 0, 1] := frameCoord_torsionRotation_e3 _ 1
  have hinext : IsInextensible v v :=
    ⟨by simp [v, dotProduct, Fin.sum_univ_three], by simp [v, dotProduct, Fin.sum_univ_three]⟩
  have hunsh : IsUnshearable v v (R s t) (Rd s t) :=
    ⟨congrFun hfc_vd 0, congrFun hfc_vd 1, congrFun hfc_v 0, congrFun hfc_v 1⟩
  have hve : elasticTangent v v (R s t) (Rd s t) = 0 := by
    rw [elasticTangent_eq_zero_iff]
    have hRdT : (Rd s t).1ᵀ * (Rd s t).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Rd s t).2.1
    calc
      v = (R s t).1 *ᵥ stdBasis 2 := by rw [hv_dir, director_def]
      _ = ((R s t).1 * ((Rd s t).1ᵀ * (Rd s t).1)) *ᵥ stdBasis 2 := by
        rw [hRdT, Matrix.mul_one]
      _ = ((R s t).1 * (Rd s t).1ᵀ) *ᵥ ((Rd s t).1 *ᵥ stdBasis 2) := by
        rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (elasticRot (R s t) (Rd s t)).1 *ᵥ v := by
        rw [← director_def, director_torsionRotation_two, stdBasis_two, elasticRot_def,
          Submonoid.coe_mul, specialOrthogonal_inv_val]
  obtain ⟨dRs, hdRs, hu_eq⟩ := rotAxialDeriv_torsionRotation (hφs s t)
  obtain ⟨dRds, hdRds, hud_eq⟩ := rotAxialDeriv_torsionRotation (hφds s t)
  obtain ⟨dRt, hdRt, hw_eq⟩ := rotAxialDeriv_torsionRotation (hφt s t)
  have hJ : inertiaTensor I₁₁ I₂₂ (R s t) *ᵥ ![0, 0, dt_φ s t] =
      ![0, 0, (I₁₁ + I₂₂) * dt_φ s t] := by
    have he3 : (![0, 0, dt_φ s t] : Fin 3 → ℝ) = dt_φ s t • director (R s t) 2 := by
      rw [director_torsionRotation_two, stdBasis_two]
      ext i; fin_cases i <;> simp
    rw [he3, Matrix.mulVec_smul, inertiaTensor_mulVec_director_two,
      director_torsionRotation_two, stdBasis_two]
    ext i; fin_cases i <;> simp [mul_comm]
  refine ⟨hr, hv_dir, hinext, hunsh, hve,
    ⟨dRs, hdRs, hu_eq, by rw [hu_eq, frameCoord_torsionRotation_e3]⟩,
    ⟨dRds, hdRds, hud_eq, by rw [hud_eq, frameCoord_torsionRotation_e3]⟩,
    ⟨dRt, hdRt, hw_eq⟩, hJ⟩

/-- Section 5.1 constitutive reduction (`eq:quadenergy`, lines `1161-1168`): for diagonal stiffness
and viscosity matrices `A, B, A_d, B_d, M, M_d` and quadratic free energy
`ψ = quadraticFreeEnergy A B psi_d` with
`psi_d(u_d, v_d) = (1/2) u_d · A_d u_d + (1/2) (v_d - e_3) · B_d (v_d - e_3)`, under the
isolated-torsion ansatz `u_d = ![0, 0, u_d3]`, `u = ![0, 0, u_3]`, `v = v_d = ![0, 0, 1]`,
`∂_t u = ![0, 0, dt_u]`:
* the partial gradients with respect to `u` and `u_d` are `![0, 0, A₃₃ (u_3 - u_d3)]` and
  `![0, 0, -A₃₃ (u_3 - u_d3) + A_{d,33} u_d3]`,
* the constitutive couple `m_vec = ∂_u ψ + M ∂_t u` has `m_0 = m_1 = 0` and
  `m_2 = A₃₃ (u_3 - u_d3) + M₃₃ dt_u`, and
* the natural twist evolution `M_d ∂_t u_d = -∂_{u_d} ψ` reduces to
  `M_{d,33} (M_d⁻¹ *ᵥ (-∂_{u_d} ψ)) 2 = A₃₃ (u_3 - u_d3) - A_{d,33} u_d3` with vanishing first
  two components. -/
theorem isolatedTorsion_quadEnergy_grad
    (a1 a2 a3 b1 b2 b3 ad1 ad2 ad3 bd1 bd2 bd3 m1 m2 m3 md1 md2 md3 : ℝ)
    (_hm1 : m1 ≠ 0) (_hm2 : m2 ≠ 0) (_hm3 : m3 ≠ 0)
    (hmd1 : md1 ≠ 0) (hmd2 : md2 ≠ 0) (hmd3 : md3 ≠ 0)
    (ud_val u_val dt_u : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a1, a2, a3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![b1, b2, b3]
    let Ad : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![ad1, ad2, ad3]
    let Bd : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![bd1, bd2, bd3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![m1, m2, m3]
    let Md : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![md1, md2, md3]
    let psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun ud vd ↦
      (1 / 2 : ℝ) * (ud ⬝ᵥ (Ad *ᵥ ud)) +
        (1 / 2 : ℝ) * ((vd - stdBasis 2) ⬝ᵥ (Bd *ᵥ (vd - stdBasis 2)))
    let psi := quadraticFreeEnergy A B psi_d
    let ud : Fin 3 → ℝ := ![0, 0, ud_val]
    let u : Fin 3 → ℝ := ![0, 0, u_val]
    let v : Fin 3 → ℝ := ![0, 0, 1]
    let dud_star : Fin 3 → ℝ :=
      Md⁻¹ *ᵥ (-gradVec (fderiv ℝ (fun z ↦ psi z v u v) ud))
    let m_vec : Fin 3 → ℝ :=
      gradVec (fderiv ℝ (fun z ↦ psi ud v z v) u) + M *ᵥ ![0, 0, dt_u]
    gradVec (fderiv ℝ (fun z ↦ psi ud v z v) u) = ![0, 0, a3 * (u_val - ud_val)] ∧
    gradVec (fderiv ℝ (fun z ↦ psi z v u v) ud) =
      ![0, 0, -a3 * (u_val - ud_val) + ad3 * ud_val] ∧
    m_vec 0 = 0 ∧ m_vec 1 = 0 ∧ m_vec 2 = a3 * (u_val - ud_val) + m3 * dt_u ∧
    (Md *ᵥ dud_star) 0 = 0 ∧ (Md *ᵥ dud_star) 1 = 0 ∧
    (Md *ᵥ dud_star) 2 = a3 * (u_val - ud_val) - ad3 * ud_val ∧
    dud_star 0 = 0 ∧ dud_star 1 = 0 ∧
    md3 * dud_star 2 = a3 * (u_val - ud_val) - ad3 * ud_val := by
  intro A B Ad Bd M Md psi_d psi ud u v dud_star m_vec
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hAd_symm : Ad.IsSymm := Matrix.isSymm_diagonal _
  have hquad_symm : ∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (x₀ : Fin 3 → ℝ), S.IsSymm →
      HasFDerivAt (fun z : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (S *ᵥ z)))
        (dotProductCLM (S *ᵥ x₀)) x₀ := by
    intro S x₀ hS
    let p (k : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
    let term (i j : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℝ ↦ S i j * (x i * x j))
        (S i j • (x₀ i • p j + x₀ j • p i)) x₀ :=
      ((p i).hasFDerivAt.mul (p j).hasFDerivAt).const_mul (S i j)
    rw [show (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (S *ᵥ x))) = fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * ((S 0 0 * (x 0 * x 0) + S 0 1 * (x 0 * x 1) + S 0 2 * (x 0 * x 2)) +
          (S 1 0 * (x 1 * x 0) + S 1 1 * (x 1 * x 1) + S 1 2 * (x 1 * x 2)) +
          (S 2 0 * (x 2 * x 0) + S 2 1 * (x 2 * x 1) + S 2 2 * (x 2 * x 2))) from
      funext fun x ↦ by simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring]
    have hsum := ((((((term 0 0).fun_add (term 0 1)).fun_add (term 0 2)).fun_add
      (((term 1 0).fun_add (term 1 1)).fun_add (term 1 2))).fun_add
      (((term 2 0).fun_add (term 2 1)).fun_add (term 2 2))))
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [dotProductCLM_apply, smul_apply, add_apply, p, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have h01 : S 1 0 = S 0 1 := congrFun (congrFun hS.eq 0) 1
    have h02 : S 2 0 = S 0 2 := congrFun (congrFun hS.eq 0) 2
    have h12 : S 2 1 = S 1 2 := congrFun (congrFun hS.eq 1) 2
    rw [h01, h02, h12]; ring
  have hu_fderiv : HasFDerivAt (fun z ↦ psi ud v z v) (dotProductCLM (A *ᵥ (u - ud))) u := by
    have hsub_ud : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z - ud)
        (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) u := by
      refine ((hasFDerivAt_id (𝕜 := ℝ) u).sub (hasFDerivAt_const ud u)).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun h ↦ by simp
    have hfn : (fun z ↦ psi ud v z v) = fun z ↦
        (1 / 2 : ℝ) * ((z - ud) ⬝ᵥ (A *ᵥ (z - ud))) +
          ((1 / 2 : ℝ) * ((v - v) ⬝ᵥ (B *ᵥ (v - v))) + psi_d ud v) := by
      ext z; simp [psi, quadraticFreeEnergy_def]
    rw [hfn]
    refine (((hquad_symm A (u - ud) hA_symm).comp u hsub_ud).add_const
      ((1 / 2 : ℝ) * ((v - v) ⬝ᵥ (B *ᵥ (v - v))) + psi_d ud v)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun h ↦ by simp [dotProductCLM_apply]
  have hgrad_u : gradVec (fderiv ℝ (fun z ↦ psi ud v z v) u) = ![0, 0, a3 * (u_val - ud_val)] := by
    rw [hu_fderiv.fderiv, gradVec_dotProductCLM]
    ext i; fin_cases i <;> simp [A, u, ud, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hud_fderiv : HasFDerivAt (fun z ↦ psi z v u v)
      (dotProductCLM (-(A *ᵥ (u - ud)) + Ad *ᵥ ud)) ud := by
    have hsub_u : HasFDerivAt (fun z : Fin 3 → ℝ ↦ u - z)
        (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ud := by
      refine ((hasFDerivAt_const u ud).sub (hasFDerivAt_id (𝕜 := ℝ) ud)).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun h ↦ by simp
    have ht1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * ((u - z) ⬝ᵥ (A *ᵥ (u - z))))
        ((dotProductCLM (A *ᵥ (u - ud))).comp (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) ud :=
      (hquad_symm A (u - ud) hA_symm).comp ud hsub_u
    have ht3 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ psi_d z v) (dotProductCLM (Ad *ᵥ ud)) ud := by
      simpa [psi_d] using (hquad_symm Ad ud hAd_symm).add_const
        ((1 / 2 : ℝ) * ((v - stdBasis 2) ⬝ᵥ (Bd *ᵥ (v - stdBasis 2))))
    have hfn : (fun z ↦ psi z v u v) = fun z ↦
        (1 / 2 : ℝ) * ((u - z) ⬝ᵥ (A *ᵥ (u - z))) +
          (1 / 2 : ℝ) * ((v - v) ⬝ᵥ (B *ᵥ (v - v))) + psi_d z v := by
      ext z; simp [psi, quadraticFreeEnergy_def]
    rw [hfn]
    refine ((ht1.add_const ((1 / 2 : ℝ) * ((v - v) ⬝ᵥ (B *ᵥ (v - v))))).add ht3).congr_fderiv ?_
    ext h; simp [dotProductCLM_apply, neg_dotProduct, add_dotProduct]
  have hgrad_ud : gradVec (fderiv ℝ (fun z ↦ psi z v u v) ud) =
      ![0, 0, -a3 * (u_val - ud_val) + ad3 * ud_val] := by
    rw [hud_fderiv.fderiv, gradVec_dotProductCLM]
    ext i; fin_cases i <;>
      simp [A, Ad, u, ud, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hm_eq : m_vec = ![0, 0, a3 * (u_val - ud_val) + m3 * dt_u] := by
    dsimp only [m_vec]; rw [hgrad_u]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMd_inv : Md⁻¹ = Matrix.diagonal ![md1⁻¹, md2⁻¹, md3⁻¹] :=
    Matrix.inv_eq_left_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Md, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ hmd1,
          inv_mul_cancel₀ hmd2, inv_mul_cancel₀ hmd3])
  have hdud_eq : dud_star = ![0, 0, (a3 * (u_val - ud_val) - ad3 * ud_val) / md3] := by
    dsimp only [dud_star]; rw [hgrad_ud, hMd_inv]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
    ring
  have hMd_mul : Md *ᵥ dud_star = ![0, 0, a3 * (u_val - ud_val) - ad3 * ud_val] := by
    rw [hdud_eq]
    ext i; fin_cases i <;>
      simp [Md, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_div_cancel₀ _ hmd3]
  refine ⟨hgrad_u, hgrad_ud, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrFun hm_eq 0
  · simpa using congrFun hm_eq 1
  · simpa using congrFun hm_eq 2
  · simpa using congrFun hMd_mul 0
  · simpa using congrFun hMd_mul 1
  · simpa using congrFun hMd_mul 2
  · simpa using congrFun hdud_eq 0
  · simpa using congrFun hdud_eq 1
  · simp [congrFun hdud_eq 2, mul_div_cancel₀ _ hmd3]

/-- Section 5.1 dimensionless rescaling and quasi-static/homogeneous reductions (`eq:phieq`–
`eq:nattwist`, lines `1196-1228`): under the rescaling
`s̄ = s / L`, `t̄ = t / T`, `φ̄(s̄, t̄) = φ(L s̄, T t̄)`, `ū = L u`, `ū_d = L u_d`,
`α = A₃₃ T² / (ρA L⁴)`, `α_d = A_{d,33} T² / (ρA L⁴)`, `μ = T M₃₃ / (ρA L⁴)`,
`μ_d = T M_{d,33} / (ρA L⁴)`, `ν = (I₁₁ + I₂₂) / (ρA L²)`, `m̄ = (T² / (ρA L³)) m`:
1. the physical PDEs `eq:phieq`–`eq:upeq` and `s = L` torque boundary condition transform into
   the dimensionless PDEs `ν ∂_{t̄}^2 φ̄ = α (∂_{s̄}^2 φ̄ - ∂_{s̄} ū_d) + μ ∂_{t̄} ∂_{s̄}^2 φ̄`,
   `μ_d ∂_{t̄} ū_d = α (∂_{s̄} φ̄ - ū_d) - α_d ū_d`, and the `s̄ = 1` boundary condition;
2. for homogeneous natural twist `ū_d(t̄)`, integrating `eq:upeq` over `s̄ ∈ [0, 1]` with
   `φ̄(0, t̄) = 0` yields `eq:upequniform` (`μ_d ∂_{t̄} ū_d = α (φ̄(1, t̄) - ū_d) - α_d ū_d`);
3. in the quasi-static limit `ν = 0` (`eq:quasistatic`), when `ū` and `ū_d` are homogeneous in
   `s̄` with `φ̄(s̄, t̄) = s̄ * ū(t̄)`, we have `φ̄(1, t̄) =
     ū(t̄)` and `eq:twist`–`eq:nattwist`. -/
theorem isolatedTorsion_dimensionless_reduction
    {L T rhoA Jsum A33 Ad33 M33 Md33 : ℝ}
    (hL : L ≠ 0) (hT : T ≠ 0) (hrhoA : rhoA ≠ 0)
    (u u_d ds_φ dss_φ dtt_φ dt_dss_φ dt_u ds_ud dt_ud : ℝ → ℝ → ℝ)
    (m_end : ℝ → ℝ)
    (hu_phys : ∀ s t, u s t = ds_φ s t)
    (hphys_pde : ∀ s t,
      Jsum * dtt_φ s t = A33 * (dss_φ s t - ds_ud s t) + M33 * dt_dss_φ s t)
    (hphys_ud : ∀ s t,
      Md33 * dt_ud s t = A33 * (u s t - u_d s t) - Ad33 * u_d s t)
    (hphys_bc : ∀ t,
      A33 * (u L t - u_d L t) + M33 * dt_u L t = m_end t) :
    let α : ℝ := A33 * T ^ 2 / (rhoA * L ^ 4)
    let αd : ℝ := Ad33 * T ^ 2 / (rhoA * L ^ 4)
    let μ : ℝ := T * M33 / (rhoA * L ^ 4)
    let μd : ℝ := T * Md33 / (rhoA * L ^ 4)
    let ν : ℝ := Jsum / (rhoA * L ^ 2)
    let ud_bar : ℝ → ℝ → ℝ := fun sb tb ↦ L * u_d (L * sb) (T * tb)
    let ds_φ_bar : ℝ → ℝ → ℝ := fun sb tb ↦ L * ds_φ (L * sb) (T * tb)
    let dss_φ_bar : ℝ → ℝ → ℝ := fun sb tb ↦ L ^ 2 * dss_φ (L * sb) (T * tb)
    let dtt_φ_bar : ℝ → ℝ → ℝ := fun sb tb ↦ T ^ 2 * dtt_φ (L * sb) (T * tb)
    let dt_dss_φ_bar : ℝ → ℝ → ℝ := fun sb tb ↦ T * L ^ 2 * dt_dss_φ (L * sb) (T * tb)
    let ds_ud_bar : ℝ → ℝ → ℝ := fun sb tb ↦ L ^ 2 * ds_ud (L * sb) (T * tb)
    let dt_ud_bar : ℝ → ℝ → ℝ := fun sb tb ↦ T * L * dt_ud (L * sb) (T * tb)
    let dt_u_bar_1 : ℝ → ℝ := fun tb ↦ T * L * dt_u L (T * tb)
    let m_bar : ℝ → ℝ := fun tb ↦ T ^ 2 / (rhoA * L ^ 3) * m_end (T * tb)
    (∀ sb tb, ν * dtt_φ_bar sb tb =
      α * (dss_φ_bar sb tb - ds_ud_bar sb tb) + μ * dt_dss_φ_bar sb tb) ∧
    (∀ sb tb, μd * dt_ud_bar sb tb =
      α * (ds_φ_bar sb tb - ud_bar sb tb) - αd * ud_bar sb tb) ∧
    (∀ tb, α * (ds_φ_bar 1 tb - ud_bar 1 tb) + μ * dt_u_bar_1 tb = m_bar tb) ∧
    (∀ (φ_b : ℝ → ℝ → ℝ) (u_b ud_b dt_ud_b : ℝ → ℝ) (tb : ℝ),
      φ_b 0 tb = 0 →
      (∀ sb ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun σ ↦ φ_b σ tb) (u_b sb) sb) →
      ContinuousOn u_b (Set.uIcc 0 1) →
      (∀ sb, μd * dt_ud_b tb = α * (u_b sb - ud_b tb) - αd * ud_b tb) →
      μd * dt_ud_b tb = α * (φ_b 1 tb - ud_b tb) - αd * ud_b tb) ∧
    (∀ (u_hom du_hom ud_hom dud_hom m_hom : ℝ → ℝ) (tb : ℝ),
      let φ_hom : ℝ → ℝ → ℝ := fun sb τ ↦ sb * u_hom τ
      φ_hom 1 tb = u_hom tb ∧
      (∀ sb, HasDerivAt (fun σ ↦ φ_hom σ tb) (u_hom tb) sb) ∧
      (α * (u_hom tb - ud_hom tb) + μ * du_hom tb = m_hom tb →
        μ * du_hom tb + α * u_hom tb - α * ud_hom tb = m_hom tb) ∧
      (μd * dud_hom tb = α * (u_hom tb - ud_hom tb) - αd * ud_hom tb →
        μd * dud_hom tb - α * u_hom tb + (α + αd) * ud_hom tb = 0)) := by
  intro α αd μ μd ν ud_bar ds_φ_bar dss_φ_bar dtt_φ_bar dt_dss_φ_bar
    ds_ud_bar dt_ud_bar dt_u_bar_1 m_bar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sb tb
    have hp := hphys_pde (L * sb) (T * tb)
    dsimp only [ν, α, μ, dtt_φ_bar, dss_φ_bar, ds_ud_bar, dt_dss_φ_bar]
    have hmul := congrArg (· * (T ^ 2 / (rhoA * L ^ 2))) hp
    field_simp [hL, hT, hrhoA] at hmul ⊢
    linear_combination hmul
  · intro sb tb
    have hp := hphys_ud (L * sb) (T * tb)
    rw [hu_phys] at hp
    dsimp only [μd, α, αd, dt_ud_bar, ds_φ_bar, ud_bar]
    have hmul := congrArg (· * (T ^ 2 / (rhoA * L ^ 3))) hp
    field_simp [hL, hT, hrhoA] at hmul ⊢
    linear_combination hmul
  · intro tb
    have hbc := hphys_bc (T * tb)
    rw [hu_phys] at hbc
    dsimp only [α, μ, ds_φ_bar, ud_bar, dt_u_bar_1, m_bar]
    rw [mul_one]
    have hmul := congrArg (· * (T ^ 2 / (rhoA * L ^ 3))) hbc
    field_simp [hL, hT, hrhoA] at hmul ⊢
    linear_combination hmul
  · intro φ_b u_b ud_b dt_ud_b tb hφ0 hφd hu_cont hloc
    have hftc : ∫ sb in (0 : ℝ)..1, u_b sb = φ_b 1 tb := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφd hu_cont.intervalIntegrable,
        hφ0, sub_zero]
    have hint : ∫ sb in (0 : ℝ)..1, (α * (u_b sb - ud_b tb) - αd * ud_b tb) =
        α * (φ_b 1 tb - ud_b tb) - αd * ud_b tb := by
      have hfn : (fun sb ↦ α * (u_b sb - ud_b tb) - αd * ud_b tb) =
          fun sb ↦ α * u_b sb - (α * ud_b tb + αd * ud_b tb) := by ext sb; ring
      rw [hfn, intervalIntegral.integral_sub (hu_cont.intervalIntegrable.const_mul α)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, hftc,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      ring
    have hconst : ∫ _sb in (0 : ℝ)..1, μd * dt_ud_b tb = μd * dt_ud_b tb := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [← hconst, ← hint]
    exact intervalIntegral.integral_congr fun sb _ ↦ hloc sb
  · intro u_hom du_hom ud_hom dud_hom m_hom tb φ_hom
    refine ⟨by simp [φ_hom], fun sb ↦ ?_, fun h1 ↦ by linarith, fun h2 ↦ by linarith⟩
    simpa [φ_hom] using (hasDerivAt_id sb).mul_const (u_hom tb)

/-! ### Quasi-static motion: stress relaxation (Section 5.2) -/

/-- Equation `(5.18)`: Duhamel integral for the natural twist `u_d(t)` driven by a twist
history `u(τ)` with zero initial natural twist for `t ≤ 0`. -/
noncomputable def relaxationNatTwist (α αd μd : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (α / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u τ

lemma relaxationNatTwist_zero_of_le_zero (α αd μd : ℝ) {u : ℝ → ℝ}
    (hu0 : ∀ τ < 0, u τ = 0) {t : ℝ} (ht : t ≤ 0) :
    relaxationNatTwist α αd μd u t = 0 := by
  unfold relaxationNatTwist
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · have hzero : ∫ τ in t..(0 : ℝ), Real.exp (-((α + αd) / μd) * (t - τ)) * u τ = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
      have hae_ne : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hae_ne] with τ hτ0 hτ
      have hτ_neg : τ < 0 := lt_of_le_of_ne (Set.uIoc_of_le hlt.le ▸ hτ).2 hτ0
      simp [hu0 τ hτ_neg]
    rw [intervalIntegral.integral_symm, hzero, neg_zero, mul_zero]

/-- Equation `(5.19)` (`eq:apptorsion`): applied torsion `m(t)` corresponding to a prescribed
twist history `u` (with derivative `du`). -/
noncomputable def relaxationAppliedTorsion (α αd μd μ : ℝ) (u du : ℝ → ℝ) (t : ℝ) : ℝ :=
  μ * du t + α * u t -
    (α ^ 2 / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u τ

/-- Equivalence between `relaxationAppliedTorsion` (`eq:apptorsion`) and `eq:twist` expressed via
`relaxationNatTwist`. -/
theorem relaxationAppliedTorsion_eq (α αd μd μ : ℝ) (u du : ℝ → ℝ) (t : ℝ) :
    relaxationAppliedTorsion α αd μd μ u du t =
      μ * du t + α * u t - α * relaxationNatTwist α αd μd u t := by
  unfold relaxationAppliedTorsion relaxationNatTwist
  ring

/-- Vanishing of `relaxationAppliedTorsion` for `t < 0` when `u(τ) = 0` and `du(τ) = 0` for
`τ < 0`. -/
theorem relaxationAppliedTorsion_zero_of_lt_zero (α αd μd μ : ℝ) {u du : ℝ → ℝ}
    (hu0 : ∀ τ < 0, u τ = 0) (hdu0 : ∀ τ < 0, du τ = 0) {t : ℝ} (ht : t < 0) :
    relaxationAppliedTorsion α αd μd μ u du t = 0 := by
  rw [relaxationAppliedTorsion_eq, hu0 t ht, hdu0 t ht,
    relaxationNatTwist_zero_of_le_zero α αd μd hu0 ht.le]
  ring

/-- Vanishing of `relaxationAppliedTorsion` for `t ≤ 0` when `u(τ) = 0` for `τ ≤ 0` and
`du(t) = 0` for `t ≤ 0`. -/
theorem relaxationAppliedTorsion_zero_of_le_zero (α αd μd μ : ℝ) {u du : ℝ → ℝ}
    (hu0 : ∀ τ ≤ 0, u τ = 0) (hdu0 : ∀ τ ≤ 0, du τ = 0) {t : ℝ} (ht : t ≤ 0) :
    relaxationAppliedTorsion α αd μd μ u du t = 0 := by
  rw [relaxationAppliedTorsion_eq, hu0 t ht, hdu0 t ht,
    relaxationNatTwist_zero_of_le_zero α αd μd (fun τ hτ ↦ hu0 τ hτ.le) ht]
  ring

/-- Equation `(5.17)`–`(5.18)`: for continuous `u`, `u_d(t)` given by `relaxationNatTwist`
satisfies the natural twist evolution ODE `μ_d u̇_d(t) - α u(t) + (α + α_d) u_d(t) = 0`. -/
theorem hasDerivAt_relaxationNatTwist {α αd μd : ℝ} (hμd : μd ≠ 0)
    {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    ∃ dud : ℝ,
      HasDerivAt (relaxationNatTwist α αd μd u) dud t ∧
      μd * dud - α * u t + (α + αd) * relaxationNatTwist α αd μd u t = 0 := by
  let k : ℝ := (α + αd) / μd
  let g : ℝ → ℝ := fun τ ↦ Real.exp (k * τ) * u τ
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu
  have hint_deriv : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (nhds t)) hg.continuousAt
  have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (-k * x)) (-k * Real.exp (-k * t)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) t := by
      simpa using (hasDerivAt_id t).const_mul (-k)
    rw [show (fun x : ℝ ↦ Real.exp (-k * x)) = Real.exp ∘ (fun x : ℝ ↦ -k * x) by rfl,
      show -k * Real.exp (-k * t) = Real.exp (-k * t) * (-k) by ring]
    exact (Real.hasDerivAt_exp (-k * t)).comp t h1
  have hprod_deriv : HasDerivAt (fun x ↦ Real.exp (-k * x) * ∫ τ in (0 : ℝ)..x, g τ)
      ((-k * Real.exp (-k * t)) * (∫ τ in (0 : ℝ)..t, g τ) + Real.exp (-k * t) * g t) t :=
    hexp_deriv.mul hint_deriv
  have hfun_eq : relaxationNatTwist α αd μd u =
      fun x ↦ (α / μd) * (Real.exp (-k * x) * ∫ τ in (0 : ℝ)..x, g τ) := by
    ext x
    unfold relaxationNatTwist
    congr 1
    rw [(intervalIntegral.integral_const_mul (Real.exp (-k * x)) g).symm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [g, k]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun_eq]
  refine ⟨(α / μd) * ((-k * Real.exp (-k * t)) * (∫ τ in (0 : ℝ)..t, g τ) +
      Real.exp (-k * t) * g t), hprod_deriv.const_mul (α / μd), ?_⟩
  have hexp_cancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  dsimp only [g, k]
  calc
    μd * ((α / μd) * ((-((α + αd) / μd) * Real.exp (-((α + αd) / μd) * t)) *
        (∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ) +
        Real.exp (-((α + αd) / μd) * t) * (Real.exp ((α + αd) / μd * t) * u t))) -
      α * u t +
      (α + αd) * ((α / μd) * (Real.exp (-((α + αd) / μd) * t) *
        ∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ))
        = (μd * (α / μd)) *
            ((-((α + αd) / μd) * Real.exp (-((α + αd) / μd) * t)) *
              (∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ) +
              (Real.exp (-((α + αd) / μd) * t) * Real.exp ((α + αd) / μd * t)) * u t) -
          α * u t +
          (α + αd) * ((α / μd) * (Real.exp (-((α + αd) / μd) * t) *
            ∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ)) := by ring
    _ = α * ((-((α + αd) / μd) * Real.exp (-((α + αd) / μd) * t)) *
              (∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ) + 1 * u t) -
          α * u t +
          (α + αd) * ((α / μd) * (Real.exp (-((α + αd) / μd) * t) *
            ∫ τ in (0 : ℝ)..t, Real.exp ((α + αd) / μd * τ) * u τ)) := by
        rw [mul_div_cancel₀ _ hμd, hexp_cancel]
    _ = 0 := by ring

/-- Equation `(5.19)`: the Heaviside unit step function. -/
noncomputable def heaviside (t : ℝ) : ℝ := if t < 0 then 0 else 1

lemma heaviside_def (t : ℝ) : heaviside t = if t < 0 then 0 else 1 := rfl

/-- Equation `(5.21)`: limiting natural twist `u_d(t)` for `t ≥ 0` under a step twist
`u(τ) = u₀ H(τ)`. -/
noncomputable def stepRelaxationNatTwist (α αd μd u₀ t : ℝ) : ℝ :=
  (α / (α + αd)) * u₀ * (1 - Real.exp (-((α + αd) / μd) * t))

/-- Equation `(5.22)` (regular part for `t ≥ 0`): viscoelastic relaxation torque following the
initial Dirac impulse `μ u₀ δ(t)`. -/
noncomputable def stepRelaxationRegTorsion (α αd u₀ μd t : ℝ) : ℝ :=
  ((α * αd) / (α + αd)) * u₀ + (α ^ 2 / (α + αd)) * u₀ * Real.exp (-((α + αd) / μd) * t)

lemma integral_exp_step_kernel {α αd μd : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (t : ℝ) :
    (α / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * 1 =
      stepRelaxationNatTwist α αd μd 1 t := by
  let k : ℝ := (α + αd) / μd
  have hk0 : k ≠ 0 := div_ne_zero (add_pos hα hαd).ne' hμd.ne'
  have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ k⁻¹ * Real.exp (-k * (t - τ))) (Real.exp (-k * (t - x)) * 1) x := by
    intro x _
    have h1 : HasDerivAt (fun τ ↦ -k * (t - τ)) k x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-k)
    have h2 : HasDerivAt (fun τ ↦ Real.exp (-k * (t - τ))) (Real.exp (-k * (t - x)) * k) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-k * (t - x))).comp x h1
    convert h2.const_mul k⁻¹ using 1
    field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable 0 t)]
  dsimp only [k, stepRelaxationNatTwist]
  rw [sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp [hk0, (add_pos hα hαd).ne', hμd.ne']

lemma eventually_one_div_add_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) ≤ c := by
  filter_upwards [eventually_gt_atTop (Nat.ceil c⁻¹)] with n hn
  have hceil : c⁻¹ < (n : ℝ) := by exact_mod_cast Nat.lt_of_ceil_lt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (inv_pos.mpr hc) hceil
  have h1 : (n : ℝ)⁻¹ < c := (inv_lt_comm₀ hc hn_pos).mp hceil
  have h2 : 1 < c * (n : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ hn_pos] at h1
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Equations `(5.20)`–`(5.22)`: for any sequence of `C^1` step-regularizing twist histories
`u_n` (`u_n(τ) = 0` for `τ ≤ 0`, `u_n(τ) = u₀` for `τ ≥ 1/(n+1)`, `|u_n(τ)| ≤ |u₀|`),
1. `u_{d,n}(t) → (α / (α + α_d)) u₀ (1 - e^{-((α+α_d)/μ_d) t})` pointwise for every `t ≥ 0`;
2. `m_n(t) = relaxationAppliedTorsion α αd μd μ (u n) (du n) t` converges in the sense of
   distributions on `(-R, R)` (for any `R > 0` and any `C^1` test function `φ`) to
   `μ u₀ φ(0) + ∫_0^R [ (α α_d / (α + α_d)) u₀ +`
   `(α² / (α + α_d)) u₀ e^{-((α+α_d)/μ_d) t} ] φ(t) dt`. -/
theorem stepRelaxation_limit_and_distribution
    {α αd μd μ u₀ : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd)
    {u : ℕ → ℝ → ℝ} {du : ℕ → ℝ → ℝ}
    (hu_cont : ∀ n, Continuous (u n))
    (hdu_cont : ∀ n, Continuous (du n))
    (hu_deriv : ∀ n t, HasDerivAt (u n) (du n t) t)
    (hu_neg : ∀ n τ, τ ≤ 0 → u n τ = 0)
    (hu_pos : ∀ (n : ℕ) (τ : ℝ), (1 : ℝ) / ((n : ℝ) + 1) ≤ τ → u n τ = u₀)
    (hu_bound : ∀ n τ, |u n τ| ≤ |u₀|) :
    (∀ t ≥ 0, Tendsto (fun n ↦ relaxationNatTwist α αd μd (u n) t) atTop
      (nhds (stepRelaxationNatTwist α αd μd u₀ t))) ∧
    (∀ (R : ℝ), 0 < R → ∀ (φ dφ : ℝ → ℝ),
      Continuous dφ → (∀ t, HasDerivAt φ (dφ t) t) →
      Tendsto
        (fun n ↦ ∫ t in (-R)..R,
          relaxationAppliedTorsion α αd μd μ (u n) (du n) t * φ t)
        atTop
        (nhds (μ * u₀ * φ 0 +
          ∫ t in (0 : ℝ)..R, stepRelaxationRegTorsion α αd u₀ μd t * φ t))) := by
  have hud_conv_pos : ∀ t > 0, Tendsto (fun n ↦ relaxationNatTwist α αd μd (u n) t) atTop
      (nhds (stepRelaxationNatTwist α αd μd u₀ t)) := by
    intro t ht
    have hstep : stepRelaxationNatTwist α αd μd u₀ t =
        (α / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u₀ := by
      have h1 := integral_exp_step_kernel hα hαd hμd t
      have h2 : stepRelaxationNatTwist α αd μd u₀ t = u₀ * stepRelaxationNatTwist α αd μd 1 t := by
        unfold stepRelaxationNatTwist; ring
      rw [h2, ← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hstep]
    refine Tendsto.const_mul (α / μd) ?_
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ) -
        (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u₀)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ n : ℕ in atTop,
          ‖(∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ) -
            (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u₀)‖ ≤
          (2 * |u₀|) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
        filter_upwards [eventually_one_div_add_le ht] with n hn_lt_t
        have hn_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hker_cont : Continuous (fun τ ↦ Real.exp (-((α + αd) / μd) * (t - τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        have hsub_int :
            (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ) -
            (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u₀) =
            ∫ τ in (0 : ℝ)..t,
              (Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ -
               Real.exp (-((α + αd) / μd) * (t - τ)) * u₀) :=
          (intervalIntegral.integral_sub
            (hker_cont.mul (hu_cont n) |>.intervalIntegrable 0 t)
            ((hker_cont.mul continuous_const).intervalIntegrable 0 t)).symm
        have hsub_cont : Continuous (fun τ ↦
            Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ -
            Real.exp (-((α + αd) / μd) * (t - τ)) * u₀) :=
          (hker_cont.mul (hu_cont n)).sub (hker_cont.mul continuous_const)
        rw [hsub_int,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_cont.intervalIntegrable 0 ((1 : ℝ) / ((n : ℝ) + 1)))
            (hsub_cont.intervalIntegrable ((1 : ℝ) / ((n : ℝ) + 1)) t)]
        have htail : ∫ τ in ((1 : ℝ) / ((n : ℝ) + 1))..t,
            (Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ -
             Real.exp (-((α + αd) / μd) * (t - τ)) * u₀) = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
            intervalIntegral.integral_zero]
          filter_upwards with τ hτ
          have hτ_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ τ := (Set.uIoc_of_le hn_lt_t ▸ hτ).1.le
          rw [hu_pos n τ hτ_ge, sub_self]
        rw [htail, add_zero]
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun τ ↦
            Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ -
            Real.exp (-((α + αd) / μd) * (t - τ)) * u₀)
          (C := 2 * |u₀|) (a := 0) (b := (1 : ℝ) / ((n : ℝ) + 1)) fun τ hτ ↦ ?_
        · have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          simpa [Real.norm_eq_abs, abs_of_pos hpos_den, mul_comm] using hnorm_le
        · have hτ_le : τ ≤ t := (Set.uIoc_of_le hn_pos.le ▸ hτ).2.trans hn_lt_t
          have hexp_le : Real.exp (-((α + αd) / μd) * (t - τ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hk_pos : 0 < (α + αd) / μd := div_pos (add_pos hα hαd) hμd
            nlinarith
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          have habs_sub : |u n τ - u₀| ≤ 2 * |u₀| := by
            linarith [abs_sub (u n τ) u₀, hu_bound n τ]
          calc
            Real.exp (-((α + αd) / μd) * (t - τ)) * |u n τ - u₀|
                ≤ 1 * (2 * |u₀|) := mul_le_mul hexp_le habs_sub (abs_nonneg _) zero_le_one
            _ = 2 * |u₀| := one_mul _
      have hlim0 : Tendsto (fun n : ℕ ↦ (2 * |u₀|) * ((1 : ℝ) / ((n : ℝ) + 1)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := 2 * |u₀|)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
    simpa using hdiff_lim.add_const
      (∫ τ in (0 : ℝ)..t, Real.exp (-((α + αd) / μd) * (t - τ)) * u₀)
  have hud_conv : ∀ t ≥ 0, Tendsto (fun n ↦ relaxationNatTwist α αd μd (u n) t) atTop
      (nhds (stepRelaxationNatTwist α αd μd u₀ t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [relaxationNatTwist, stepRelaxationNatTwist]
    · exact hud_conv_pos t hgt
  refine ⟨hud_conv, ?_⟩
  intro R hR φ dφ hdφ_cont hφ_deriv
  simp_rw [relaxationAppliedTorsion_eq]
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ_deriv x).continuousAt
  have hdirac : Tendsto (fun n ↦ ∫ t in (-R)..R, du n t * φ t) atTop (nhds (u₀ * φ 0)) := by
    have hibp : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ R →
        ∫ t in (-R)..R, du n t * φ t =
          u₀ * φ ((1 : ℝ) / ((n : ℝ) + 1)) -
            ∫ t in (0 : ℝ)..((1 : ℝ) / ((n : ℝ) + 1)), u n t * dφ t := by
      intro n hnR
      have hn_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hleft : ∫ t in (-R)..(0 : ℝ), du n t * φ t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        filter_upwards with t ht
        have ht0 : t ≤ 0 := (Set.uIoc_of_le (neg_nonpos.mpr hR.le) ▸ ht).2
        have hdu0 : du n t = 0 := by
          by_cases ht_lt : t < 0
          · have hconst : ∀ᶠ y in nhds t, u n y = 0 := by
              filter_upwards [Iio_mem_nhds ht_lt] with y hy
              exact hu_neg n y hy.le
            have hd0 : HasDerivAt (u n) 0 t :=
              (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hconst
            exact HasDerivAt.unique (hu_deriv n t) hd0
          · obtain rfl : t = 0 := le_antisymm ht0 (not_lt.mp ht_lt)
            have hleft_lim : Tendsto (slope (u n) 0)
                (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with y hy
              simp [slope_def_field, hu_neg n y (le_of_lt hy), hu_neg n 0 le_rfl]
            have hright_lim : Tendsto (slope (u n) 0)
                (nhdsWithin 0 (Set.Iio 0)) (nhds (du n 0)) :=
              (hasDerivAt_iff_tendsto_slope.mp (hu_deriv n 0)).mono_left
                (nhdsWithin_mono 0 fun (_ : ℝ) (hy : _ < (0 : ℝ)) ↦ ne_of_lt hy)
            exact tendsto_nhds_unique hright_lim hleft_lim
        simp [hdu0]
      have hright : ∫ t in ((1 : ℝ) / ((n : ℝ) + 1))..R, du n t * φ t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        filter_upwards with t ht
        have ht_gt : (1 : ℝ) / ((n : ℝ) + 1) < t := (Set.uIoc_of_le hnR ▸ ht).1
        have hconst : ∀ᶠ y in nhds t, u n y = u₀ := by
          filter_upwards [Ioi_mem_nhds ht_gt] with y hy
          exact hu_pos n y hy.le
        have hd0 : HasDerivAt (u n) 0 t :=
          (hasDerivAt_const t u₀).congr_of_eventuallyEq hconst
        rw [HasDerivAt.unique (hu_deriv n t) hd0, zero_mul]
      have hduφ_cont : Continuous (fun t ↦ du n t * φ t) := (hdu_cont n).mul hφ_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hduφ_cont.intervalIntegrable (-R) 0)
          (hduφ_cont.intervalIntegrable 0 R),
        hleft, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hduφ_cont.intervalIntegrable 0 ((1 : ℝ) / ((n : ℝ) + 1)))
          (hduφ_cont.intervalIntegrable ((1 : ℝ) / ((n : ℝ) + 1)) R),
        hright, add_zero]
      have hftc := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hu_deriv n t) (fun t _ ↦ hφ_deriv t)
        ((hdu_cont n).intervalIntegrable 0 ((1 : ℝ) / ((n : ℝ) + 1)))
        (hdφ_cont.intervalIntegrable 0 ((1 : ℝ) / ((n : ℝ) + 1)))
      change ∫ t in (0 : ℝ)..((1 : ℝ) / ((n : ℝ) + 1)), du n t * φ t = _
      rw [hftc, hu_neg n 0 le_rfl, hu_pos n _ le_rfl, zero_mul, sub_zero]
      ring
    have hrem : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((1 : ℝ) / ((n : ℝ) + 1)), u n t * dφ t)
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hdφ_cont.continuousOn : ContinuousOn dφ (Set.Icc 0 1))
      have hbound : ∀ n : ℕ,
          ‖∫ t in (0 : ℝ)..((1 : ℝ) / ((n : ℝ) + 1)), u n t * dφ t‖ ≤
          (|u₀| * max Mφ 0) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
        intro n
        have hn_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hn_le1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ u n t * dφ t) (C := |u₀| * max Mφ 0)
          (a := 0) (b := (1 : ℝ) / ((n : ℝ) + 1)) fun t ht ↦ ?_
        · have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          simpa [Real.norm_eq_abs, abs_of_pos hpos_den, mul_comm] using h1
        · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(Set.uIoc_of_le hn_pos.le ▸ ht).1.le, (Set.uIoc_of_le hn_pos.le ▸ ht).2.trans hn_le1⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hu_bound n t) ((hMφ t ht_mem).trans (le_max_left _ _))
            (abs_nonneg _) (abs_nonneg _)
      have hlim0 : Tendsto (fun n : ℕ ↦ (|u₀| * max Mφ 0) * ((1 : ℝ) / ((n : ℝ) + 1)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := |u₀| * max Mφ 0)).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0
    have hmain_lim : Tendsto (fun n : ℕ ↦
        u₀ * φ ((1 : ℝ) / ((n : ℝ) + 1)) -
          ∫ t in (0 : ℝ)..((1 : ℝ) / ((n : ℝ) + 1)), u n t * dφ t)
        atTop (nhds (u₀ * φ 0 - 0)) :=
      (tendsto_const_nhds.mul
        (hφ_cont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)).sub hrem
    rw [sub_zero] at hmain_lim
    refine hmain_lim.congr' ?_
    filter_upwards [eventually_one_div_add_le hR] with n hnR
    exact (hibp n hnR).symm
  have hcont_ud : ∀ n, Continuous (relaxationNatTwist α αd μd (u n)) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_relaxationNatTwist hμd.ne' (hu_cont n) t).choose_spec.1.continuousAt
  have hreg : Tendsto (fun n ↦ ∫ t in (-R)..R,
      (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t)
      atTop (nhds (∫ t in (0 : ℝ)..R, stepRelaxationRegTorsion α αd u₀ μd t * φ t)) := by
    have hrewrite : ∀ n,
        ∫ t in (-R)..R, (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t =
        ∫ t in (0 : ℝ)..R, (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t := by
      intro n
      have hcont_f : Continuous (fun t ↦
          (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t) :=
        ((continuous_const.mul (hu_cont n)).sub (continuous_const.mul (hcont_ud n))).mul hφ_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (-R) 0) (hcont_f.intervalIntegrable 0 R)]
      have h0 : ∫ t in (-R)..(0 : ℝ),
          (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        filter_upwards with t ht
        have ht0 : t ≤ 0 := (Set.uIoc_of_le (neg_nonpos.mpr hR.le) ▸ ht).2
        rw [hu_neg n t ht0,
          relaxationNatTwist_zero_of_le_zero α αd μd (fun τ hτ ↦ hu_neg n τ hτ.le) ht0]
        ring
      rw [h0, zero_add]
    simp_rw [hrewrite]
    obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_cont.continuousOn : ContinuousOn φ (Set.Icc 0 R))
    let Bφ : ℝ := max Cφ 0
    have hreg_eq : ∀ t > 0, α * u₀ - α * stepRelaxationNatTwist α αd μd u₀ t =
        stepRelaxationRegTorsion α αd u₀ μd t := by
      intro t _
      unfold stepRelaxationNatTwist stepRelaxationRegTorsion
      have hne : α + αd ≠ 0 := (add_pos hα hαd).ne'
      field_simp [hne]
      ring
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (α * |u₀| + α * ((α / μd) * (R * |u₀|))) * Bφ)
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      intervalIntegrable_const ?_
    · exact (((continuous_const.mul (hu_cont n)).sub
        (continuous_const.mul (hcont_ud n))).mul hφ_cont).aestronglyMeasurable
    · filter_upwards with t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) R :=
        ⟨(Set.uIoc_of_le hR.le ▸ ht).1.le, (Set.uIoc_of_le hR.le ▸ ht).2⟩
      have hud_bd : |relaxationNatTwist α αd μd (u n) t| ≤ (α / μd) * (R * |u₀|) := by
        unfold relaxationNatTwist
        rw [abs_mul, abs_of_pos (div_pos hα hμd)]
        gcongr
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun τ ↦ Real.exp (-((α + αd) / μd) * (t - τ)) * u n τ)
          (C := |u₀|) (a := 0) (b := t) fun τ hτ ↦ ?_
        · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht_mem.1, mul_comm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right ht_mem.2 (abs_nonneg _))
        · have hτ_le : τ ≤ t := (Set.uIoc_of_le ht_mem.1 ▸ hτ).2
          have hexp_le : Real.exp (-((α + αd) / μd) * (t - τ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hk_pos : 0 < (α + αd) / μd := div_pos (add_pos hα hαd) hμd
            nlinarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            Real.exp (-((α + αd) / μd) * (t - τ)) * |u n τ|
                ≤ 1 * |u₀| := mul_le_mul hexp_le (hu_bound n τ) (abs_nonneg _) zero_le_one
            _ = |u₀| := one_mul _
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ((hCφ t ht_mem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      calc
        |α * u n t - α * relaxationNatTwist α αd μd (u n) t|
            ≤ |α * u n t| + |α * relaxationNatTwist α αd μd (u n) t| := abs_sub _ _
        _ = α * |u n t| + α * |relaxationNatTwist α αd μd (u n) t| := by
            rw [abs_mul, abs_mul, abs_of_pos hα]
        _ ≤ α * |u₀| + α * ((α / μd) * (R * |u₀|)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hu_bound n t) hα.le)
              (mul_le_mul_of_nonneg_left hud_bd hα.le)
    · filter_upwards with t ht
      have ht_pos : 0 < t := (Set.uIoc_of_le hR.le ▸ ht).1
      have hu_lim : Tendsto (fun n ↦ u n t) atTop (nhds u₀) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_one_div_add_le ht_pos] with n hn_le
        exact (hu_pos n t hn_le).symm
      rw [← hreg_eq t ht_pos]
      exact (((tendsto_const_nhds.mul hu_lim).sub
        (tendsto_const_nhds.mul (hud_conv t ht_pos.le))).mul tendsto_const_nhds)
  have hcomb : ∀ n,
      (∫ t in (-R)..R, (μ * du n t + α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t) =
      μ * (∫ t in (-R)..R, du n t * φ t) +
        (∫ t in (-R)..R, (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t) := by
    intro n
    have h1 : IntervalIntegrable (fun t ↦ μ * (du n t * φ t)) volume (-R) R :=
      ((hdu_cont n).mul hφ_cont |>.const_mul μ).intervalIntegrable (-R) R
    have h2 : IntervalIntegrable
        (fun t ↦ (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t) volume (-R) R :=
      (((continuous_const.mul (hu_cont n)).sub (continuous_const.mul (hcont_ud n))).mul
        hφ_cont).intervalIntegrable (-R) R
    have hfun : (fun t ↦
        (μ * du n t + α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t) =
        fun t ↦ μ * (du n t * φ t) +
          (α * u n t - α * relaxationNatTwist α αd μd (u n) t) * φ t := by ext t; ring
    rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  simp_rw [hcomb]
  have hlim_tot := (tendsto_const_nhds (x := μ).mul hdirac).add hreg
  simpa only [mul_assoc] using hlim_tot

private noncomputable def cubicStepSpline (u₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    if t < 1 / ((n : ℝ) + 1) then
      let r := ((n : ℝ) + 1) * t
      u₀ * (3 * r ^ 2 - 2 * r ^ 3)
    else u₀

private noncomputable def cubicStepSplineDeriv (u₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    if t < 1 / ((n : ℝ) + 1) then
      let r := ((n : ℝ) + 1) * t
      u₀ * ((n : ℝ) + 1) * (6 * r * (1 - r))
    else 0

private lemma hasDerivAt_cubicStepSpline (u₀ : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (cubicStepSpline u₀ n) (cubicStepSplineDeriv u₀ n t) t := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by positivity
  let p : ℝ → ℝ := fun τ ↦ u₀ * (3 * (k * τ) ^ 2 - 2 * (k * τ) ^ 3)
  let dp : ℝ → ℝ := fun τ ↦ u₀ * k * (6 * (k * τ) * (1 - k * τ))
  have hp_deriv : ∀ τ, HasDerivAt p (dp τ) τ := fun τ ↦ by
    have hr : HasDerivAt (fun x ↦ k * x) k τ := by simpa using (hasDerivAt_id τ).const_mul k
    have hpoly : HasDerivAt (fun x ↦ u₀ * (3 * (k * x) ^ 2 - 2 * (k * x) ^ 3))
        (u₀ * (3 * (2 * (k * τ) ^ 1 * k) - 2 * (3 * (k * τ) ^ 2 * k))) τ :=
      (((hr.pow 2).const_mul 3).sub ((hr.pow 3).const_mul 2)).const_mul u₀
    convert hpoly using 1
    dsimp only [dp]; ring
  have hp0 : p 0 = 0 := by simp [p]
  have hp1 : p (1 / k) = u₀ := by simp [p, hk.ne']; ring
  have hdp0 : dp 0 = 0 := by simp [dp]
  have hdp1 : dp (1 / k) = 0 := by simp [dp, hk.ne']
  let q : ℝ → ℝ := fun τ ↦ if τ < 1 / k then p τ else u₀
  let dq : ℝ → ℝ := fun τ ↦ if τ < 1 / k then dp τ else 0
  have hq_eq_1k : q (1 / k) = u₀ := ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim
  have hdq_eq_1k : dq (1 / k) = 0 := ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim
  have hq_deriv : ∀ τ, HasDerivAt q (dq τ) τ := fun τ ↦ by
    rcases lt_trichotomy τ (1 / k) with hlt | rfl | hgt
    · have hev : q =ᶠ[𝓝 τ] p := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ (h hy).elim
      have hdq : dq τ = dp τ := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
      rw [hdq]
      exact (hp_deriv τ).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt q 0 (Set.Iic (1 / k)) (1 / k) := by
        rw [← hdp1]
        refine (hp_deriv (1 / k)).hasDerivWithinAt.congr_of_mem (fun y hy ↦ ?_) le_rfl
        rcases eq_or_lt_of_le hy with rfl | hy_lt
        · rw [hq_eq_1k, hp1]
        · exact ite_eq_left_iff.mpr fun h ↦ (h hy_lt).elim
      have hright : HasDerivWithinAt q 0 (Set.Ici (1 / k)) (1 / k) := by
        refine (hasDerivAt_const (1 / k) u₀).hasDerivWithinAt.congr_of_mem
          (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy h).elim) le_rfl
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      rw [hdq_eq_1k]
      exact hasDerivWithinAt_univ.mp hunion
    · have hev : q =ᶠ[𝓝 τ] fun _ ↦ u₀ := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.le h).elim
      have hdq : dq τ = 0 := ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim
      rw [hdq]
      exact (hasDerivAt_const τ u₀).congr_of_eventuallyEq hev
  have hf_eq : cubicStepSpline u₀ n = fun τ ↦ if τ ≤ 0 then 0 else q τ := rfl
  have hdf_eq : cubicStepSplineDeriv u₀ n = fun τ ↦ if τ ≤ 0 then 0 else dq τ := rfl
  rw [hf_eq, hdf_eq]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else q τ) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht_neg] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ (h hy.le).elim
    have hval : (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else dq τ) t = 0 :=
      ite_eq_left_iff.mpr fun h ↦ (h ht_neg.le).elim
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else q τ) 0 (Set.Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ (h hy).elim) le_rfl
    have hright : HasDerivWithinAt (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else q τ) 0 (Set.Ici 0) 0 := by
      have h1k : (0 : ℝ) < 1 / k := by positivity
      have hq0 : q 0 = 0 := (ite_eq_left_iff.mpr fun h ↦ (h h1k).elim).trans hp0
      have hdq0 : dq 0 = 0 := (ite_eq_left_iff.mpr fun h ↦ (h h1k).elim).trans hdp0
      have hqd : HasDerivWithinAt q 0 (Set.Ici 0) 0 := by
        have h0 := (hq_deriv 0).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
        rwa [hdq0] at h0
      refine hqd.congr_of_mem (fun y hy ↦ ?_) le_rfl
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · exact (ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim).trans hq0.symm
      · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hy_pos h).elim
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    have hval : (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else dq τ) 0 = 0 :=
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
    rw [hval]
    exact hasDerivWithinAt_univ.mp hunion
  · have hev : (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else q τ) =ᶠ[𝓝 t] q := by
      filter_upwards [Ioi_mem_nhds ht_pos] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hy h).elim
    have hval : (fun τ ↦ if τ ≤ 0 then (0 : ℝ) else dq τ) t = dq t :=
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht_pos h).elim
    rw [hval]
    exact (hq_deriv t).congr_of_eventuallyEq hev

/-- Non-vacuity witness for Section 5.2 (`stepRelaxation_limit_and_distribution`, lines
`1256-1262`): for any `u₀ : ℝ`, there exists an explicit `C^1` sequence `u_n` satisfying
`u_n(τ) = 0` for `τ ≤ 0`, `u_n(τ) = u₀` for `τ ≥ 1/(n+1)`, `|u_n(τ)| ≤ |u₀|`, and `Monotone (u n)`
when `0 ≤ u₀`. -/
theorem stepRelaxation_approx_exists (u₀ : ℝ) :
    ∃ (u du : ℕ → ℝ → ℝ),
      (∀ n, Continuous (u n)) ∧
      (∀ n, Continuous (du n)) ∧
      (∀ n t, HasDerivAt (u n) (du n t) t) ∧
      (∀ n τ, τ ≤ 0 → u n τ = 0) ∧
      (∀ (n : ℕ) (τ : ℝ), (1 : ℝ) / ((n : ℝ) + 1) ≤ τ → u n τ = u₀) ∧
      (∀ n τ, |u n τ| ≤ |u₀|) ∧
      (0 ≤ u₀ → ∀ n, Monotone (u n)) := by
  refine ⟨cubicStepSpline u₀, cubicStepSplineDeriv u₀, ?_, ?_,
    hasDerivAt_cubicStepSpline u₀, ?_, ?_, ?_, ?_⟩
  · exact fun n ↦ continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_cubicStepSpline u₀ n t).continuousAt
  · intro n
    let k : ℝ := (n : ℝ) + 1
    have hk : k ≠ 0 := by positivity
    let dp : ℝ → ℝ := fun t ↦ u₀ * k * (6 * (k * t) * (1 - k * t))
    have hdp_cont : Continuous dp :=
      continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul continuous_id)))
    have hq_cont : Continuous fun t : ℝ ↦ if t < 1 / k then dp t else 0 := by
      refine Continuous.if (fun t hfr ↦ ?_) hdp_cont continuous_const
      have ht : t = 1 / k := by
        have hsub : frontier {x : ℝ | x < 1 / k} ⊆ {1 / k} := by
          rw [show {x : ℝ | x < 1 / k} = Set.Iio (1 / k) from rfl,
            frontier_eq_closure_inter_closure, closure_Iio]
          intro x ⟨hx1, hx2⟩
          refine le_antisymm hx1 (not_lt.mp fun hlt ↦ ?_)
          obtain ⟨y, hy1, hy2⟩ :=
            mem_closure_iff_nhds.mp hx2 (Set.Iio (1 / k)) (isOpen_Iio.mem_nhds hlt)
          exact hy2 hy1
        exact hsub hfr
      subst ht
      simp [dp, hk]
    have hfull : Continuous (cubicStepSplineDeriv u₀ n) := by
      change Continuous fun t : ℝ ↦ if t ≤ 0 then 0 else if t < 1 / k then dp t else 0
      refine Continuous.if (fun t hfr ↦ ?_) continuous_const hq_cont
      have ht : t = 0 := frontier_Iic_subset (0 : ℝ) hfr
      subst ht
      have hpos : (0 : ℝ) < 1 / k := by positivity
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
      simp [dp]
    exact hfull
  · intro n τ hτ
    simp [cubicStepSpline, hτ]
  · intro n τ hτ
    have hnotle : ¬ τ ≤ 0 := not_le.mpr (lt_of_lt_of_le (by positivity) hτ)
    have hnotlt : ¬ τ < 1 / ((n : ℝ) + 1) := not_lt.mpr hτ
    exact (ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim).trans
      (ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim)
  · intro n τ
    dsimp only [cubicStepSpline]
    split_ifs with h1 h2
    · simp
    · set r := ((n : ℝ) + 1) * τ
      have hr0 : 0 ≤ r := by
        have hτ0 : 0 < τ := lt_of_not_ge h1
        positivity
      have hr1 : r ≤ 1 := by
        have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [lt_div_iff₀' hk] at h2
        exact h2.le
      have hpoly0 : 0 ≤ 3 * r ^ 2 - 2 * r ^ 3 := by
        nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1)]
      have hpoly1 : 3 * r ^ 2 - 2 * r ^ 3 ≤ 1 := by
        have hfact : 1 - (3 * r ^ 2 - 2 * r ^ 3) = (1 - r) ^ 2 * (1 + 2 * r) := by ring
        have hnonneg : 0 ≤ (1 - r) ^ 2 * (1 + 2 * r) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      rw [abs_mul, abs_of_nonneg hpoly0]
      exact mul_le_of_le_one_right (abs_nonneg _) hpoly1
    · exact le_rfl
  · intro hu₀ n
    refine monotone_of_hasDerivAt_nonneg (hasDerivAt_cubicStepSpline u₀ n) fun t ↦ ?_
    dsimp only [cubicStepSplineDeriv]
    split_ifs with h1 h2
    · exact le_rfl
    · have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hr0 : 0 ≤ ((n : ℝ) + 1) * t := by nlinarith [lt_of_not_ge h1]
      rw [lt_div_iff₀' hk] at h2
      have hr1 : ((n : ℝ) + 1) * t ≤ 1 := h2.le
      exact mul_nonneg (mul_nonneg hu₀ hk.le) (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl

/-- Equation `(5.23)` and lines `1272–1273`: solid-like stress relaxation properties for
`α, α_d, μ_d > 0`:
* `u_d(∞) = (α / (α + α_d)) u₀`,
* `m(0⁺) = α u₀` and `m(∞) = (α α_d / (α + α_d)) u₀`,
* for `u₀ > 0`, `m(t)` is strictly decreasing on `ℝ` (including when `μ = 0`). -/
theorem stressRelaxation_asymptotic_and_monotone
    {α αd μd u₀ : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) :
    Tendsto (stepRelaxationNatTwist α αd μd u₀) atTop (nhds ((α / (α + αd)) * u₀)) ∧
    stepRelaxationRegTorsion α αd u₀ μd 0 = α * u₀ ∧
    Tendsto (stepRelaxationRegTorsion α αd u₀ μd) atTop
      (nhds (((α * αd) / (α + αd)) * u₀)) ∧
    (0 < u₀ → StrictAnti (stepRelaxationRegTorsion α αd u₀ μd)) := by
  have hk_pos : 0 < (α + αd) / μd := div_pos (add_pos hα hαd) hμd
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-((α + αd) / μd) * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -((α + αd) / μd) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk_pos)
    exact Real.tendsto_exp_atBot.comp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Tendsto (stepRelaxationNatTwist α αd μd u₀) atTop
        (nhds ((α / (α + αd)) * u₀ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_lim)
    simpa using h1
  · unfold stepRelaxationRegTorsion
    rw [mul_zero, Real.exp_zero, mul_one]
    have hne : α + αd ≠ 0 := (add_pos hα hαd).ne'
    field_simp [hne]
    ring
  · have h1 : Tendsto (stepRelaxationRegTorsion α αd u₀ μd) atTop
        (nhds (((α * αd) / (α + αd)) * u₀ + (α ^ 2 / (α + αd)) * u₀ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_lim)
    simpa using h1
  · intro hu₀ t₁ t₂ hlt
    unfold stepRelaxationRegTorsion
    have hc : 0 < (α ^ 2 / (α + αd)) * u₀ :=
      mul_pos (div_pos (sq_pos_of_pos hα) (add_pos hα hαd)) hu₀
    have hexp_lt : Real.exp (-((α + αd) / μd) * t₂) < Real.exp (-((α + αd) / μd) * t₁) := by
      rw [Real.exp_lt_exp]
      nlinarith
    linarith [mul_lt_mul_of_pos_left hexp_lt hc]

end Papers.arxiv_2304_04633
