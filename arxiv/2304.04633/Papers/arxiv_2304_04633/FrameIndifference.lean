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

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2304_04633.Kinematics

import PaperLib.Dynamics.RigidBody.FrameMotion
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Frame Indifference, Balance Laws, and Natural Configuration Equilibrium

This module formalizes Sections 2.2, 3.2, and 3.3 of Rajagopal and Rodriguez (`arXiv:2304.04633v1`):

* Balance laws (`eq:linmom`, `eq:angmom`), cross-sectional inertia $(\rho \mathbf{J})(s,t)$, and
  isothermal Clausius–Duhem entropy production (`eq:dissineq`, `eq:disspw`, `eq:diss1`,
  `eq:const1`).
* Frame indifference under superposed time-dependent rigid rotations $\mathbf{Q}(t) \in SO(3)$
  (`Definition 3.1`, `Definition 3.2`, `Proposition 3.3` / `\label{p:change}`) for scalar free
  energies $\psi$ and continuous-slice functionals $\mathcal{F}$ on $C([0, L]; \mathbf{Y})$.
* Natural-configuration equilibrium (`Assumption 3.4` / `ass:natural`) via partial Fréchet
  derivatives, stress-free equivalence at rest, and quadratic free energy (`eq:examplepsi`).

## Source correspondence

* Section 2.2 (`eq:dissineq`–`eq:diss1`): `outerProduct`, `inertiaTensor`, `inertiaTensor_isSymm`,
  `inertiaTensor_mulVec_director_zero`, `inertiaTensor_mulVec_director_one`,
  `inertiaTensor_mulVec_director_two`, `totalEntropyProd_nonneg_iff`,
  `isothermal_entropy_production_eq`, `isothermal_total_dissipation_eq`, `SatisfiesBalanceLaws`,
  `pointwiseDissipation_convected_eq`.
* Section 3.2 (`Definition 3.1`, `Definition 3.2`, `Proposition 3.3` / `\label{p:change}`):
  `RelatedByChangeOfFrame`, `related_rot_eq`, `related_elasticRot_eq`,
  `related_rotated_natural_eq`, `related_darboux_eq`, `related_body_strains_invariant`,
  `IsFrameIndifferentPsi`, `prop_change_psi`, `prop_change_psi_iff_related`, `IsSO3Tangent`,
  `isSO3Tangent_of_hasDerivAt`, `isSO3Tangent_inv_transpose`, `convectedRate`,
  `convectedRate_frame_invariant`, `SpatialConfigState`, `ConvectedConfigState`, `RodMotion`,
  `rodMotion_nonvacuity_witness`, `RodMotion.spatialSlice`, `RodMotion.convectedSlice`,
  `MotionRelatedByChangeOfFrame`, `IsFrameIndifferentFunctional`, `prop_change_functional`.
* Section 3.3 (`Assumption 3.4` / `ass:natural`, `eq:examplepsi`): `dotProductCLM`,
  `dotProductCLM_apply`, `gradVec`, `gradVec_dotProduct`, `gradVec_eq_zero_iff`,
  `IsNaturalConfigEnergy`, `natural_config_iff_stress_free_at_rest`, `quadraticFreeEnergy`,
  `hasFDerivAt_quadraticFreeEnergy_uv`, `quadraticFreeEnergy_isNaturalConfigEnergy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix

section MatrixExp

open scoped Matrix.Norms.Operator

private noncomputable def expCrossSO3 (ω : Fin 3 → ℝ) (t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω),
    Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup t ω⟩
private lemma expCrossSO3_zero (ω : Fin 3 → ℝ) : expCrossSO3 ω 0 = 1 := by
  ext i j; simp [expCrossSO3]
private lemma contDiff_expCrossSO3_mul_entry (ω : Fin 3 → ℝ)
    (Q₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t₂ : ℝ) (i j : Fin 3) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (expCrossSO3 ω (t - t₂) * Q₀).1 i j) := by
  have hshift : ContDiff ℝ ⊤ (fun t : ℝ ↦
      NormedSpace.exp ((t - t₂) • TauCeti.crossProductMatrix ℝ ω)) :=
    (TauCeti.contDiff_exp_smul (TauCeti.crossProductMatrix ℝ ω)).comp
      (contDiff_id.sub contDiff_const)
  let evalIJ : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (M * Q₀.1) i j
        map_add' := fun A B ↦ by simp [Matrix.add_mul]
        map_smul' := fun c A ↦ by simp }
  exact (evalIJ.contDiff.comp hshift).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)
private lemma hasDerivAt_expCrossSO3_mul_entry (ω : Fin 3 → ℝ)
    (Q₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t₂ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ : ℝ ↦ (expCrossSO3 ω (τ - t₂) * Q₀).1 i j)
      ((TauCeti.crossProductMatrix ℝ ω * Q₀.1) i j) t₂ := by
  have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t₂) 1 t₂ := by
    simpa using (hasDerivAt_id t₂).sub_const t₂
  have hexp : ∀ k : Fin 3,
      HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((τ - t₂) • TauCeti.crossProductMatrix ℝ ω) i k)
        (TauCeti.crossProductMatrix ℝ ω i k) t₂ := fun k ↦ by
    have h := (Dynamics.hasDerivAt_exp_smul_entry
      (TauCeti.crossProductMatrix ℝ ω) (t₂ - t₂) i k).comp (h := fun τ : ℝ ↦ τ - t₂) t₂ hsub
    change HasDerivAt
      (fun τ : ℝ ↦ NormedSpace.exp ((τ - t₂) • TauCeti.crossProductMatrix ℝ ω) i k)
      ((NormedSpace.exp ((t₂ - t₂) • TauCeti.crossProductMatrix ℝ ω) *
        TauCeti.crossProductMatrix ℝ ω) i k * 1) t₂ at h
    simpa using h
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hexp k).mul_const (Q₀.1 k j)
  rw [show (∑ k ∈ Finset.univ, fun τ : ℝ ↦
      NormedSpace.exp ((τ - t₂) • TauCeti.crossProductMatrix ℝ ω) i k * Q₀.1 k j) =
    fun τ : ℝ ↦ ∑ k ∈ Finset.univ,
      NormedSpace.exp ((τ - t₂) • TauCeti.crossProductMatrix ℝ ω) i k * Q₀.1 k j by
    ext τ; simp] at hsum
  simpa [expCrossSO3, Submonoid.coe_mul, Matrix.mul_apply] using hsum

end MatrixExp

open scoped Matrix.Norms.Frobenius

private noncomputable def matToFunCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private noncomputable def funToMatCLM : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma contDiff_matrix_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {f : X → Matrix (Fin 3) (Fin 3) ℝ} :
    ContDiff ℝ n f ↔ ∀ i j : Fin 3, ContDiff ℝ n (fun x ↦ f x i j) :=
  ⟨fun hf i j ↦ contDiff_pi.mp (contDiff_pi.mp (matToFunCLM.contDiff.comp hf) i) j,
   fun h ↦ funToMatCLM.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ h i j)⟩
private lemma contDiff_expCrossSO3_mul (ω : Fin 3 → ℝ)
    (Q₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t₂ : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (expCrossSO3 ω (t - t₂) * Q₀).1) :=
  contDiff_matrix_iff.mpr (contDiff_expCrossSO3_mul_entry ω Q₀ t₂)
private lemma specialOrthogonal_transpose_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp R.2.1
private lemma specialOrthogonal_mul_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 * R.1ᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp R.2.1

/-! ### Balance laws, moment of inertia, and isothermal entropy production (Section 2.2) -/

/-- Equation `(2.24)`: in an isothermal process (`q = 0`, `θ = θ₀ > 0`) with Helmholtz free energy
`ψ = e - θ₀ η`, the balance laws of energy `(2.20)` and entropy `(2.21)` yield the rescaled
point-wise rate of entropy production `ξ`. -/
theorem isothermal_entropy_production_eq {θ₀ r_heat dt_e dt_eta dt_psi xi : ℝ}
    {m n_force ds_w dst_r ds_r w : Fin 3 → ℝ}
    (hθ : θ₀ ≠ 0)
    (henergy : dt_e = n_force ⬝ᵥ dst_r + m ⬝ᵥ ds_w - (ds_r ⨯₃ n_force) ⬝ᵥ w + r_heat)
    (hentropy : dt_eta = r_heat / θ₀ + xi / θ₀)
    (hpsi : dt_psi = dt_e - θ₀ * dt_eta) :
    xi = m ⬝ᵥ ds_w + n_force ⬝ᵥ dst_r - (ds_r ⨯₃ n_force) ⬝ᵥ w - dt_psi := by
  have h1 : θ₀ * dt_eta = r_heat + xi := by
    rw [hentropy, mul_add, mul_div_cancel₀ _ hθ, mul_div_cancel₀ _ hθ]
  linarith

/-- Scalar triple product cyclic symmetry `(v × n) · w = n · (w × v)` (equation `(4.9)`). -/
lemma cross_dot_eq_dot_cross (v n_force w : Fin 3 → ℝ) :
    (v ⨯₃ n_force) ⬝ᵥ w = n_force ⬝ᵥ (w ⨯₃ v) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Equations `(4.7)`–`(4.10)`: rewriting the point-wise dissipation rate `ξ` in terms of
convected body-frame variables `𝔪 = Rᵀ m`, `𝔫 = Rᵀ n`, and partial derivatives of `ψ`. -/
theorem pointwiseDissipation_convected_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (m n_force ds_w dst_r v w dt_ud dt_vd dt_u dt_v grad_ud grad_vd grad_u grad_v : Fin 3 → ℝ)
    (hdsw : ds_w = R.1 *ᵥ dt_u)
    (hdstr : dst_r = R.1 *ᵥ dt_v + w ⨯₃ v) :
    m ⬝ᵥ ds_w + n_force ⬝ᵥ dst_r - (v ⨯₃ n_force) ⬝ᵥ w -
        (grad_ud ⬝ᵥ dt_ud + grad_vd ⬝ᵥ dt_vd + grad_u ⬝ᵥ dt_u + grad_v ⬝ᵥ dt_v) =
      (frameCoord R m - grad_u) ⬝ᵥ dt_u + (frameCoord R n_force - grad_v) ⬝ᵥ dt_v -
        grad_ud ⬝ᵥ dt_ud - grad_vd ⬝ᵥ dt_vd := by
  have hfc : ∀ z dt_z : Fin 3 → ℝ, z ⬝ᵥ (R.1 *ᵥ dt_z) = frameCoord R z ⬝ᵥ dt_z := fun z dt_z ↦ by
    rw [frameCoord_eq_transpose_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hdsw, hdstr, dotProduct_add, hfc, hfc, cross_dot_eq_dot_cross v n_force w,
    sub_dotProduct, sub_dotProduct]
  ring

/-- Outer product `a ⊗ b` of two vectors in `ℝ³` as a `3 × 3` matrix `(a ⊗ b)_{ij} = a_i b_j`. -/
def outerProduct (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ a i * b j

@[simp]
lemma outerProduct_apply (a b : Fin 3 → ℝ) (i j : Fin 3) : outerProduct a b i j = a i * b j := rfl

lemma outerProduct_mulVec (a b x : Fin 3 → ℝ) :
    outerProduct a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, outerProduct_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Cross-sectional moment of inertia tensor
`(ρ J)(s, t) = I₂₂ d₁ ⊗ d₁ + I₁₁ d₂ ⊗ d₂ + (I₁₁ + I₂₂) d₃ ⊗ d₃`. -/
def inertiaTensor (I₁₁ I₂₂ : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  I₂₂ • outerProduct (director R 0) (director R 0) +
    I₁₁ • outerProduct (director R 1) (director R 1) +
    (I₁₁ + I₂₂) • outerProduct (director R 2) (director R 2)

/-- The moment of inertia tensor `inertiaTensor I₁₁ I₂₂ R` is symmetric. -/
theorem inertiaTensor_isSymm (I₁₁ I₂₂ : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (inertiaTensor I₁₁ I₂₂ R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, inertiaTensor, Matrix.add_apply, Matrix.smul_apply,
    outerProduct_apply, smul_eq_mul]; ring

private lemma inertiaTensor_mulVec_director (I₁₁ I₂₂ : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3) :
    inertiaTensor I₁₁ I₂₂ R *ᵥ director R k =
      (if (0 : Fin 3) = k then I₂₂ else if (1 : Fin 3) = k then I₁₁ else I₁₁ + I₂₂) •
        director R k := by
  fin_cases k <;> simp [inertiaTensor, Matrix.add_mulVec, Matrix.smul_mulVec, outerProduct_mulVec,
    director_dot_director]

/-- The first director `d₁` is a principal axis of `inertiaTensor` with eigenvalue `I₂₂`. -/
theorem inertiaTensor_mulVec_director_zero (I₁₁ I₂₂ : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    inertiaTensor I₁₁ I₂₂ R *ᵥ director R 0 = I₂₂ • director R 0 := by
  simpa using inertiaTensor_mulVec_director I₁₁ I₂₂ R 0
/-- The second director `d₂` is a principal axis of `inertiaTensor` with eigenvalue `I₁₁`. -/
theorem inertiaTensor_mulVec_director_one (I₁₁ I₂₂ : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    inertiaTensor I₁₁ I₂₂ R *ᵥ director R 1 = I₁₁ • director R 1 := by
  simpa using inertiaTensor_mulVec_director I₁₁ I₂₂ R 1
/-- The third director `d₃` is a principal axis of `inertiaTensor` with eigenvalue `I₁₁ + I₂₂`. -/
theorem inertiaTensor_mulVec_director_two (I₁₁ I₂₂ : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    inertiaTensor I₁₁ I₂₂ R *ᵥ director R 2 = (I₁₁ + I₂₂) • director R 2 := by
  simpa using inertiaTensor_mulVec_director I₁₁ I₂₂ R 2

/-- Equation `(2.19)` (`eq:dissineq`): in an isothermal process with constant temperature `θ₀ > 0`,
non-negativity of the total entropy production rate `∫_0^L (ξ(s) / θ₀) ds ≥ 0` is equivalent to
non-negativity of the total dissipation rate `∫_0^L ξ(s) ds ≥ 0`. -/
theorem totalEntropyProd_nonneg_iff (L : ℝ) {θ₀ : ℝ} (hθ : 0 < θ₀) (xi : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..L, xi s / θ₀) ≥ 0 ↔ (∫ s in (0 : ℝ)..L, xi s) ≥ 0 := by
  rw [intervalIntegral.integral_div, ge_iff_le, ge_iff_le]
  exact ⟨fun h ↦ by simpa [hθ.ne'] using mul_nonneg h hθ.le, fun h ↦ div_nonneg h hθ.le⟩

/-- Equation `(2.25)` (`eq:diss1`): integrating point-wise entropy production over `[0, L]`. -/
theorem isothermal_total_dissipation_eq (L : ℝ) {θ₀ : ℝ} (hθ : θ₀ ≠ 0)
    (r_heat dt_e dt_eta dt_psi xi : ℝ → ℝ)
    (m n_force ds_w dst_r ds_r w : ℝ → Fin 3 → ℝ)
    (henergy : ∀ s ∈ Set.uIcc 0 L,
      dt_e s = n_force s ⬝ᵥ dst_r s + m s ⬝ᵥ ds_w s -
        (ds_r s ⨯₃ n_force s) ⬝ᵥ w s + r_heat s)
    (hentropy : ∀ s ∈ Set.uIcc 0 L, dt_eta s = r_heat s / θ₀ + xi s / θ₀)
    (hpsi : ∀ s ∈ Set.uIcc 0 L, dt_psi s = dt_e s - θ₀ * dt_eta s) :
    ∫ s in (0 : ℝ)..L, xi s =
      ∫ s in (0 : ℝ)..L,
        (m s ⬝ᵥ ds_w s + n_force s ⬝ᵥ dst_r s -
          (ds_r s ⨯₃ n_force s) ⬝ᵥ w s - dt_psi s) :=
  intervalIntegral.integral_congr fun s hs ↦
    isothermal_entropy_production_eq hθ (henergy s hs) (hentropy s hs) (hpsi s hs)

/-- Balance laws of linear momentum `(ρ A) ∂_t^2 r = ∂_s n + f` (`eq:linmom`) and angular momentum
`∂_t [(ρ J) w] = ∂_s m + ∂_s r × n + l` (`eq:angmom`) along a rod motion on `[0, L]`. -/
def SatisfiesBalanceLaws (L : ℝ) (rhoA I₁₁ I₂₂ : ℝ → ℝ)
    (r ds_r dt_r dtt_r : ℝ → ℝ → Fin 3 → ℝ)
    (R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w n_force ds_n m ds_m f l : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t : ℝ,
    HasDerivAt (fun σ ↦ r σ t) (ds_r s t) s ∧
    HasDerivAt (fun τ ↦ r s τ) (dt_r s t) t ∧
    HasDerivAt (fun τ ↦ dt_r s τ) (dtt_r s t) t ∧
    HasDerivAt (fun σ ↦ n_force σ t) (ds_n s t) s ∧
    HasDerivAt (fun σ ↦ m σ t) (ds_m s t) s ∧
    (∃ dRt : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun τ ↦ (R s τ).1) dRt t ∧ w s t = rotAxialDeriv (R s t) dRt) ∧
    rhoA s • dtt_r s t = ds_n s t + f s t ∧
    HasDerivAt (fun τ ↦ inertiaTensor (I₁₁ s) (I₂₂ s) (R s τ) *ᵥ w s τ)
      (ds_m s t + ds_r s t ⨯₃ n_force s t + l s t) t

/-- Non-vacuity witness for `SatisfiesBalanceLaws` on a uniform straight rod under axial tension. -/
theorem satisfiesBalanceLaws_static_witness :
    SatisfiesBalanceLaws 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun s _ ↦ ![0, 0, s]) (fun _ _ ↦ ![0, 0, 1]) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ ![0, 0, 1]) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro s _ t
  refine ⟨hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;>
        [exact hasDerivAt_const s 0; exact hasDerivAt_const s 0; exact hasDerivAt_id s],
    hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const s _,
    hasDerivAt_const s _, ⟨0, hasDerivAt_const t _, by
      rw [rotAxialDeriv_def, Matrix.zero_mul, axialVector_def]
      ext i; fin_cases i <;> simp⟩, by simp, ?_⟩
  have hcross : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1] = 0 := by ext i; fin_cases i <;> simp
  simpa [hcross] using hasDerivAt_const t (0 : Fin 3 → ℝ)

/-! ### Frame indifference (Section 3.2) -/

/-- Definition 3.1: configurations `((v_d, R_d), (v, R))` and
`((\tilde{v}_d, \tilde{R}_d), (\tilde{v}, \tilde{R}))` are *related by a change of frame* via
`Q ∈ SO(3)`. -/
def RelatedByChangeOfFrame (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v_d : Fin 3 → ℝ) (R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (tilde_v_d : Fin 3 → ℝ) (tilde_R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (tilde_v : Fin 3 → ℝ) (tilde_R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  tilde_v_d = Q.1 *ᵥ v_d ∧
  (∀ k : Fin 3, director tilde_R_d k = Q.1 *ᵥ director R_d k) ∧
  tilde_v = Q.1 *ᵥ v ∧
  (∀ k : Fin 3, director tilde_R k = Q.1 *ᵥ director R k)

/-- Equation `(3.26)`: `\tilde{R}_d = Q R_d` and `\tilde{R} = Q R` under change of frame. -/
theorem related_rot_eq {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v_d v tilde_v_d tilde_v : Fin 3 → ℝ}
    {R_d R tilde_R_d tilde_R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : RelatedByChangeOfFrame Q v_d R_d v R tilde_v_d tilde_R_d tilde_v tilde_R) :
    tilde_R_d = Q * R_d ∧ tilde_R = Q * R := by
  obtain ⟨_, hRd, _, hR⟩ := h
  exact ⟨eq_of_director_eq fun k ↦ by
      rw [hRd k, director_def, director_def, Submonoid.coe_mul, Matrix.mulVec_mulVec],
    eq_of_director_eq fun k ↦ by
      rw [hR k, director_def, director_def, Submonoid.coe_mul, Matrix.mulVec_mulVec]⟩

/-- Equation `(3.27)`: `\tilde{R}_e = Q R_e Q⁻¹` under change of frame. -/
theorem related_elasticRot_eq {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v_d v tilde_v_d tilde_v : Fin 3 → ℝ}
    {R_d R tilde_R_d tilde_R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : RelatedByChangeOfFrame Q v_d R_d v R tilde_v_d tilde_R_d tilde_v tilde_R) :
    elasticRot tilde_R tilde_R_d = Q * elasticRot R R_d * Q⁻¹ := by
  obtain ⟨hRd, hR⟩ := related_rot_eq h
  rw [elasticRot_def, hR, hRd, _root_.mul_inv_rev, elasticRot_def]; group

/-- Equation `(3.28)`: `\tilde{R}_e \tilde{u}_d = Q (R_e u_d)` and
`\tilde{R}_e \tilde{v}_d = Q (R_e v_d)`. -/
theorem related_rotated_natural_eq {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v_d v tilde_v_d tilde_v u_d tilde_u_d : Fin 3 → ℝ}
    {R_d R tilde_R_d tilde_R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : RelatedByChangeOfFrame Q v_d R_d v R tilde_v_d tilde_R_d tilde_v tilde_R)
    (hud : tilde_u_d = Q.1 *ᵥ u_d) :
    (elasticRot tilde_R tilde_R_d).1 *ᵥ tilde_u_d = Q.1 *ᵥ ((elasticRot R R_d).1 *ᵥ u_d) ∧
    (elasticRot tilde_R tilde_R_d).1 *ᵥ tilde_v_d = Q.1 *ᵥ ((elasticRot R R_d).1 *ᵥ v_d) := by
  rw [related_elasticRot_eq h, hud, h.1]
  refine ⟨?_, ?_⟩ <;>
    simp [Submonoid.coe_mul, specialOrthogonal_inv_val, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      specialOrthogonal_transpose_mul]

/-- Under a spatially uniform change of frame `Q ∈ SO(3)`, `\tilde{u}_d = Q u_d` and
`\tilde{u} = Q u`. -/
theorem related_darboux_eq {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v_d v tilde_v_d tilde_v : ℝ → Fin 3 → ℝ}
    {R_d R tilde_R_d tilde_R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dRd dR dtilde_Rd dtilde_R : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (hrel : ∀ σ, RelatedByChangeOfFrame Q (v_d σ) (R_d σ) (v σ) (R σ)
      (tilde_v_d σ) (tilde_R_d σ) (tilde_v σ) (tilde_R σ))
    (hRd : HasDerivAt (fun σ ↦ (R_d σ).1) dRd s)
    (hR : HasDerivAt (fun σ ↦ (R σ).1) dR s)
    (htRd : HasDerivAt (fun σ ↦ (tilde_R_d σ).1) dtilde_Rd s)
    (htR : HasDerivAt (fun σ ↦ (tilde_R σ).1) dtilde_R s) :
    rotAxialDeriv (tilde_R_d s) dtilde_Rd = Q.1 *ᵥ rotAxialDeriv (R_d s) dRd ∧
    rotAxialDeriv (tilde_R s) dtilde_R = Q.1 *ᵥ rotAxialDeriv (R s) dR := by
  obtain ⟨hQ_Rd, hax_Rd⟩ := rotAxialDeriv_const_mul Q hRd
  obtain ⟨hQ_R, hax_R⟩ := rotAxialDeriv_const_mul Q hR
  have hfun_Rd : (fun σ ↦ (tilde_R_d σ).1) = fun σ ↦ (Q * R_d σ).1 :=
    funext fun σ ↦ congrArg Subtype.val (related_rot_eq (hrel σ)).1
  have hfun_R : (fun σ ↦ (tilde_R σ).1) = fun σ ↦ (Q * R σ).1 :=
    funext fun σ ↦ congrArg Subtype.val (related_rot_eq (hrel σ)).2
  exact ⟨by rw [(related_rot_eq (hrel s)).1, HasDerivAt.unique htRd (hfun_Rd ▸ hQ_Rd), hax_Rd],
    by rw [(related_rot_eq (hrel s)).2, HasDerivAt.unique htR (hfun_R ▸ hQ_R), hax_R]⟩

/-- Equation `(3.29)`: convected body-frame strains `(𝔲_d, 𝔳_d, 𝔲, 𝔳)` are frame-invariant. -/
theorem related_body_strains_invariant {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v_d v tilde_v_d tilde_v u_d u tilde_u_d tilde_u : Fin 3 → ℝ}
    {R_d R tilde_R_d tilde_R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : RelatedByChangeOfFrame Q v_d R_d v R tilde_v_d tilde_R_d tilde_v tilde_R)
    (hud : tilde_u_d = Q.1 *ᵥ u_d) (hu : tilde_u = Q.1 *ᵥ u) :
    frameCoord tilde_R_d tilde_u_d = frameCoord R_d u_d ∧
    frameCoord tilde_R_d tilde_v_d = frameCoord R_d v_d ∧
    frameCoord tilde_R tilde_u = frameCoord R u ∧
    frameCoord tilde_R tilde_v = frameCoord R v := by
  obtain ⟨hRd, hR⟩ := related_rot_eq h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [frameCoord_eq_transpose_mulVec, hRd, hR, hud, hu, h.1, h.2.2.1,
      Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      specialOrthogonal_transpose_mul]

private lemma so3_mulVec_ne_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) : Q.1 *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
  simpa [Matrix.mulVec_mulVec, specialOrthogonal_transpose_mul] using congrArg (Q.1ᵀ *ᵥ ·) h0

private lemma relatedByChangeOfFrame_self (Q R_d R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v_d v : Fin 3 → ℝ) :
    RelatedByChangeOfFrame Q v_d R_d v R (Q.1 *ᵥ v_d) (Q * R_d) (Q.1 *ᵥ v) (Q * R) :=
  ⟨rfl, fun k ↦ by simp [director_def, Submonoid.coe_mul, Matrix.mulVec_mulVec],
   rfl, fun k ↦ by simp [director_def, Submonoid.coe_mul, Matrix.mulVec_mulVec]⟩

/-- Definition 3.2 (first part): frame indifference of a scalar free energy `ψ`. -/
def IsFrameIndifferentPsi
    (ψ : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (Q R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u_d v_d u v : Fin 3 → ℝ),
    v_d ≠ 0 → v ≠ 0 →
      ψ (Q * R)
        (Q.1 *ᵥ ((elasticRot R R_d).1 *ᵥ u_d))
        (Q.1 *ᵥ ((elasticRot R R_d).1 *ᵥ v_d))
        (Q.1 *ᵥ u)
        (Q.1 *ᵥ v) =
      ψ R ((elasticRot R R_d).1 *ᵥ u_d) ((elasticRot R R_d).1 *ᵥ v_d) u v

/-- Proposition 3.3 (`\label{p:change}`, first part): `ψ` is frame indifferent iff it factors
through the convected body-frame strains `(𝔲_d, 𝔳_d, 𝔲, 𝔳)`. -/
theorem prop_change_psi
    (ψ : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsFrameIndifferentPsi ψ ↔
      ∃ ψ_hat : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
        ∀ (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u_d v_d u v : Fin 3 → ℝ),
          v_d ≠ 0 → v ≠ 0 →
            ψ R ((elasticRot R R_d).1 *ᵥ u_d) ((elasticRot R R_d).1 *ᵥ v_d) u v =
              ψ_hat (frameCoord R_d u_d) (frameCoord R_d v_d)
                (frameCoord R u) (frameCoord R v) := by
  constructor
  · intro hfi
    refine ⟨fun ud vd u v ↦ ψ 1 ud vd u v, fun R R_d u_d v_d u v hvd hv ↦ ?_⟩
    have h1 := hfi R⁻¹ R R_d u_d v_d u v hvd hv
    simp only [inv_mul_cancel, specialOrthogonal_inv_val, ← frameCoord_eq_transpose_mulVec,
      frameCoord_elasticRot_mulVec] at h1
    exact h1.symm
  · rintro ⟨ψ_hat, hrep⟩ Q R R_d u_d v_d u v hvd hv
    have hrel := relatedByChangeOfFrame_self Q R_d R v_d v
    obtain ⟨hrot_ud, hrot_vd⟩ := related_rotated_natural_eq hrel (u_d := u_d) rfl
    obtain ⟨h1, h2, h3, h4⟩ := related_body_strains_invariant hrel (u_d := u_d) (u := u) rfl rfl
    rw [← hrot_ud, ← hrot_vd, hrep (Q * R) (Q * R_d) (Q.1 *ᵥ u_d) (Q.1 *ᵥ v_d)
        (Q.1 *ᵥ u) (Q.1 *ᵥ v) (so3_mulVec_ne_zero Q hvd) (so3_mulVec_ne_zero Q hv),
      h1, h2, h3, h4, ← hrep R R_d u_d v_d u v hvd hv]

/-- Equivalence between `IsFrameIndifferentPsi` and invariance under `RelatedByChangeOfFrame`. -/
theorem prop_change_psi_iff_related
    (ψ : Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsFrameIndifferentPsi ψ ↔
      ∀ (Q R R_d tilde_R tilde_R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (u_d v_d u v tilde_u_d tilde_v_d tilde_u tilde_v : Fin 3 → ℝ),
        RelatedByChangeOfFrame Q v_d R_d v R tilde_v_d tilde_R_d tilde_v tilde_R →
        tilde_u_d = Q.1 *ᵥ u_d → tilde_u = Q.1 *ᵥ u → v_d ≠ 0 → v ≠ 0 →
        ψ tilde_R
          ((elasticRot tilde_R tilde_R_d).1 *ᵥ tilde_u_d)
          ((elasticRot tilde_R tilde_R_d).1 *ᵥ tilde_v_d)
          tilde_u tilde_v =
        ψ R ((elasticRot R R_d).1 *ᵥ u_d) ((elasticRot R R_d).1 *ᵥ v_d) u v := by
  constructor
  · intro hfi Q R R_d tilde_R tilde_R_d u_d v_d u v tilde_u_d tilde_v_d tilde_u tilde_v
      hrel hud hu hvd hv
    obtain ⟨_, hR⟩ := related_rot_eq hrel
    obtain ⟨hrot_ud, hrot_vd⟩ := related_rotated_natural_eq hrel hud
    rw [hrot_ud, hrot_vd, hR, hu, hrel.2.2.1]; exact hfi Q R R_d u_d v_d u v hvd hv
  · intro hrel_inv Q R R_d u_d v_d u v hvd hv
    have hrel := relatedByChangeOfFrame_self Q R_d R v_d v
    obtain ⟨hrot_ud, hrot_vd⟩ := related_rotated_natural_eq hrel (u_d := u_d) rfl
    simpa only [hrot_ud, hrot_vd] using hrel_inv Q R R_d (Q * R) (Q * R_d) u_d v_d u v
      (Q.1 *ᵥ u_d) (Q.1 *ᵥ v_d) (Q.1 *ᵥ u) (Q.1 *ᵥ v) hrel rfl rfl hvd hv

/-- Tangent-space condition `dQᵀ Q + Qᵀ dQ = 0` for `dQ` at `Q ∈ SO(3)`. -/
def IsSO3Tangent (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dQ : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  dQᵀ * Q.1 + Q.1ᵀ * dQ = 0

lemma isSO3Tangent_of_hasDerivAt {Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dQ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hQ : HasDerivAt (fun τ ↦ (Q τ).1) dQ t) : IsSO3Tangent (Q t) dQ := by
  have hprod := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hQ) hQ
  rw [show (fun τ ↦ (Q τ).1ᵀ * (Q τ).1) = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) from
    funext fun τ ↦ specialOrthogonal_transpose_mul (Q τ)] at hprod
  exact HasDerivAt.unique hprod (hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ))

lemma isSO3Tangent_inv_transpose {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3Tangent R dR) :
    IsSO3Tangent R⁻¹ dRᵀ := by
  unfold IsSO3Tangent at hR ⊢
  rw [specialOrthogonal_inv_val, Matrix.transpose_transpose]
  have hRR := specialOrthogonal_mul_transpose R
  calc dR * R.1ᵀ + R.1 * dRᵀ
      = R.1 * (dRᵀ * R.1 + R.1ᵀ * dR) * R.1ᵀ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc R.1 (dRᵀ * R.1) R.1ᵀ,
          Matrix.mul_assoc dRᵀ R.1 R.1ᵀ, hRR, Matrix.mul_one,
          ← Matrix.mul_assoc R.1 R.1ᵀ dR, hRR, Matrix.one_mul, add_comm]
    _ = 0 := by rw [hR, Matrix.mul_zero, Matrix.zero_mul]

/-- Product-rule formula for the convected time derivative `∂_t (Rᵀ z) = dRᵀ z + Rᵀ ∂_t z`. -/
def convectedRate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dR : Matrix (Fin 3) (Fin 3) ℝ) (z dt_z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dRᵀ *ᵥ z + R.1ᵀ *ᵥ dt_z

lemma convectedRate_frame_invariant {Q R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dQ dR : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsSO3Tangent Q dQ) (z dt_z : Fin 3 → ℝ) :
    convectedRate (Q * R) (dQ * R.1 + Q.1 * dR) (Q.1 *ᵥ z) (dQ *ᵥ z + Q.1 *ᵥ dt_z) =
      convectedRate R dR z dt_z := by
  simp only [convectedRate, Submonoid.coe_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have h1 : R.1ᵀ * dQᵀ * Q.1 + R.1ᵀ * Q.1ᵀ * dQ = 0 := by
    rw [show R.1ᵀ * dQᵀ * Q.1 + R.1ᵀ * Q.1ᵀ * dQ = R.1ᵀ * (dQᵀ * Q.1 + Q.1ᵀ * dQ) by
        simp only [Matrix.mul_add, Matrix.mul_assoc], hQ, Matrix.mul_zero]
  calc ((R.1ᵀ * dQᵀ + dRᵀ * Q.1ᵀ) * Q.1) *ᵥ z +
        ((R.1ᵀ * Q.1ᵀ * dQ) *ᵥ z + (R.1ᵀ * Q.1ᵀ * Q.1) *ᵥ dt_z)
      = (R.1ᵀ * dQᵀ * Q.1 + R.1ᵀ * Q.1ᵀ * dQ) *ᵥ z +
          (dRᵀ * (Q.1ᵀ * Q.1)) *ᵥ z + (R.1ᵀ * (Q.1ᵀ * Q.1)) *ᵥ dt_z := by
        simp only [Matrix.add_mul, Matrix.add_mulVec, Matrix.mul_assoc]; abel
    _ = dRᵀ *ᵥ z + R.1ᵀ *ᵥ dt_z := by
        rw [h1, Matrix.zero_mulVec, zero_add]
        simp only [specialOrthogonal_transpose_mul, Matrix.mul_one]

/-- Spatial configuration and strain-rate state space `Y` (`SO(3) × (ℝ³)⁸`). -/
abbrev SpatialConfigState : Type :=
  Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Convected body-frame strain and strain-rate state space `\mathscr{Y}` (`(ℝ³)⁸`). -/
abbrev ConvectedConfigState : Type :=
  (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- A $C^2$ two-parameter family of natural and current configurations of a special Cosserat rod. -/
structure RodMotion where
  /-- Natural tangent vector field `v_d(s, t) ∈ ℝ³ \ {0}`. -/
  v_d : ℝ → ℝ → Fin 3 → ℝ
  /-- Current tangent vector field `v(s, t) ∈ ℝ³ \ {0}`. -/
  v : ℝ → ℝ → Fin 3 → ℝ
  /-- Natural director rotation field `R_d(s, t) ∈ SO(3)`. -/
  R_d : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Current director rotation field `R(s, t) ∈ SO(3)`. -/
  R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  contDiff_vd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v_d p.1 p.2)
  contDiff_v : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v p.1 p.2)
  contDiff_Rd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (R_d p.1 p.2).1)
  contDiff_R : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (R p.1 p.2).1)
  vd_ne_zero : ∀ s t : ℝ, v_d s t ≠ 0
  v_ne_zero : ∀ s t : ℝ, v s t ≠ 0

/-- Non-vacuity witness for `RodMotion` with `M.R 0 0 ≠ 1` and `M.v 0 0 ≠ M.v_d 0 0`. -/
theorem rodMotion_nonvacuity_witness :
    ∃ M : RodMotion, M.R 0 0 ≠ 1 ∧ M.v 0 0 ≠ M.v_d 0 0 := by
  let R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rotationOfDirectors ![0, 1, 0] ![-1, 0, 0]
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
  refine ⟨{
    v_d := fun _ _ ↦ ![0, 0, 1], v := fun _ _ ↦ ![0, 0, 2]
    R_d := fun _ _ ↦ 1, R := fun _ t ↦ expCrossSO3 ![0, 0, 1] t * R₀
    contDiff_vd := contDiff_const, contDiff_v := contDiff_const, contDiff_Rd := contDiff_const
    contDiff_R := contDiff_matrix_iff.mpr fun i j ↦ by
      have h : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (expCrossSO3 ![0, 0, 1] (p.2 - 0) * R₀).1 i j) :=
        (contDiff_expCrossSO3_mul_entry ![0, 0, 1] R₀ 0 i j).comp contDiff_snd
      simpa only [sub_zero] using h
    vd_ne_zero := fun _ _ h ↦ by have h2 := congrFun h 2; norm_num at h2
    v_ne_zero := fun _ _ h ↦ by have h2 := congrFun h 2; norm_num at h2
  }, fun h1 ↦ by
    have hd := congrFun (congrArg (fun R ↦ director R 0) h1) 0
    change director (expCrossSO3 ![0, 0, 1] 0 * R₀) 0 0 = director 1 0 0 at hd
    rw [expCrossSO3_zero, one_mul, director_rotationOfDirectors_zero] at hd
    simp only [director_def, Submonoid.coe_one, Matrix.one_mulVec, stdBasis_apply] at hd
    norm_num at hd,
  fun hv ↦ by have h2 := congrFun hv 2; norm_num at h2⟩

/-- Spatial derivative matrix `∂_s R(s, t)` of a `RodMotion`. -/
noncomputable def RodMotion.dRs (M : RodMotion) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R p.1 p.2).1 i j) (s, t) (1, 0)
/-- Time derivative matrix `∂_t R(s, t)` of a `RodMotion`. -/
noncomputable def RodMotion.dRt (M : RodMotion) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R p.1 p.2).1 i j) (s, t) (0, 1)
/-- Spatial derivative matrix `∂_s R_d(s, t)` of a `RodMotion`. -/
noncomputable def RodMotion.dRds (M : RodMotion) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R_d p.1 p.2).1 i j) (s, t) (1, 0)
/-- Spatial Darboux vector `u(s, t)` of the current director frame of `M`. -/
noncomputable def RodMotion.u (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  rotAxialDeriv (M.R s t) (M.dRs s t)
/-- Spatial angular velocity vector `w(s, t)` of the current director frame of `M`. -/
noncomputable def RodMotion.w (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  rotAxialDeriv (M.R s t) (M.dRt s t)
/-- Spatial Darboux vector `u_d(s, t)` of the natural director frame of `M`. -/
noncomputable def RodMotion.u_d (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  rotAxialDeriv (M.R_d s t) (M.dRds s t)
/-- Elastic rotation `R_e(s, t) = R(s, t) R_d(s, t)⁻¹` of `M`. -/
def RodMotion.R_e (M : RodMotion) (s t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  elasticRot (M.R s t) (M.R_d s t)
/-- Convected natural Darboux vector `𝔲_d(s, t) = R_d(s, t)ᵀ u_d(s, t)`. -/
noncomputable def RodMotion.bodyUd (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  frameCoord (M.R_d s t) (M.u_d s t)
/-- Convected natural tangent vector `𝔳_d(s, t) = R_d(s, t)ᵀ v_d(s, t)`. -/
def RodMotion.bodyVd (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  frameCoord (M.R_d s t) (M.v_d s t)
/-- Convected current Darboux vector `𝔲(s, t) = R(s, t)ᵀ u(s, t)`. -/
noncomputable def RodMotion.bodyU (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  frameCoord (M.R s t) (M.u s t)
/-- Convected current tangent vector `𝔳(s, t) = R(s, t)ᵀ v(s, t)`. -/
def RodMotion.bodyV (M : RodMotion) (s t : ℝ) : Fin 3 → ℝ :=
  frameCoord (M.R s t) (M.v s t)

section MotionSmoothness

private lemma contDiff_fin3_dot {n : WithTop ℕ∞} {f g : Fin 3 → ℝ × ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ n (f k)) (hg : ∀ k, ContDiff ℝ n (g k)) :
    ContDiff ℝ n (fun p ↦ ∑ k : Fin 3, f k p * g k p) := by
  simp only [Fin.sum_univ_three]
  exact (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
private lemma contDiff_matMul {n : WithTop ℕ∞} {A B : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) : ContDiff ℝ n (fun p ↦ A p * B p) :=
  contDiff_matrix_iff.mpr fun i j ↦
    contDiff_fin3_dot (fun k ↦ contDiff_matrix_iff.mp hA i k)
      (fun k ↦ contDiff_matrix_iff.mp hB k j)
private lemma contDiff_matTranspose {n : WithTop ℕ∞} {A : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ContDiff ℝ n A) : ContDiff ℝ n (fun p ↦ (A p)ᵀ) :=
  contDiff_matrix_iff.mpr fun i j ↦ contDiff_matrix_iff.mp hA j i
private lemma contDiff_matMulVec {n : WithTop ℕ∞} {A : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {x : ℝ × ℝ → Fin 3 → ℝ} (hA : ContDiff ℝ n A) (hx : ContDiff ℝ n x) :
    ContDiff ℝ n (fun p ↦ A p *ᵥ x p) :=
  contDiff_pi.mpr fun i ↦
    contDiff_fin3_dot (fun k ↦ contDiff_matrix_iff.mp hA i k) (fun k ↦ contDiff_pi.mp hx k)
private lemma contDiff1_axialVector {W : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hW : ContDiff ℝ 1 W) : ContDiff ℝ 1 (fun p ↦ axialVector (W p)) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> exact contDiff_matrix_iff.mp hW _ _
private lemma contDiff1_frameCoord {R : ℝ × ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {w : ℝ × ℝ → Fin 3 → ℝ} (hR : ContDiff ℝ 1 (fun p ↦ (R p).1)) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun p ↦ frameCoord (R p) (w p)) := by
  rw [show (fun p ↦ frameCoord (R p) (w p)) = fun p ↦ (R p).1ᵀ *ᵥ w p from
    funext fun p ↦ frameCoord_eq_transpose_mulVec (R p) (w p)]
  exact contDiff_matMulVec (contDiff_matTranspose hR) hw
private lemma contDiff1_continuous_s {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (t : ℝ) : Continuous (fun s ↦ g (s, t)) :=
  hg.continuous.comp (continuous_id.prodMk continuous_const)
private lemma contDiff1_hasDerivAt_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (s t : ℝ) :
    HasDerivAt (fun τ ↦ g (s, τ)) (fderiv ℝ g (s, t) (0, 1)) t :=
  ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
private lemma contDiff1_hasDerivAt_deriv_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (s t : ℝ) :
    HasDerivAt (fun τ ↦ g (s, τ)) (deriv (fun τ ↦ g (s, τ)) t) t := by
  have h := contDiff1_hasDerivAt_t hg s t; rwa [← h.deriv] at h
private lemma contDiff1_continuous_deriv_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    Continuous (fun s ↦ deriv (fun τ ↦ g (s, τ)) t) := by
  rw [show (fun s ↦ deriv (fun τ ↦ g (s, τ)) t) = fun s ↦ fderiv ℝ g (s, t) (0, 1) from
    funext fun s ↦ (contDiff1_hasDerivAt_t hg s t).deriv]
  exact (hg.continuous_fderiv_apply (by norm_num)).comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)
private lemma contDiff1_darboux {R : ℝ × ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hR : ContDiff ℝ 2 (fun p ↦ (R p).1)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rotAxialDeriv (R p)
      (Matrix.of fun i j ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ (R q).1 i j) p (1, 0))) := by
  refine contDiff1_axialVector (contDiff_matMul (contDiff_matrix_iff.mpr fun i j ↦ ?_)
    (contDiff_matTranspose (hR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))))
  change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ (fun q : ℝ × ℝ ↦ (R q).1 i j) p))
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
    ((contDiff_matrix_iff.mp hR i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
private lemma rodMotion_contDiff1_u (M : RodMotion) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ M.u p.1 p.2) := contDiff1_darboux M.contDiff_R
private lemma rodMotion_contDiff1_ud (M : RodMotion) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ M.u_d p.1 p.2) := contDiff1_darboux M.contDiff_Rd
private lemma continuous_slice4 {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    {g₁ : ℝ × ℝ → E₁} {g₂ : ℝ × ℝ → E₂} {g₃ : ℝ × ℝ → E₃} {g₄ : ℝ × ℝ → E₄}
    (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂)
    (h₃ : ContDiff ℝ 1 g₃) (h₄ : ContDiff ℝ 1 g₄) (t : ℝ) :
    Continuous (fun s ↦ (g₁ (s, t), g₂ (s, t), g₃ (s, t), g₄ (s, t),
      deriv (fun τ ↦ g₁ (s, τ)) t, deriv (fun τ ↦ g₂ (s, τ)) t,
      deriv (fun τ ↦ g₃ (s, τ)) t, deriv (fun τ ↦ g₄ (s, τ)) t)) :=
  (contDiff1_continuous_s h₁ t).prodMk ((contDiff1_continuous_s h₂ t).prodMk
    ((contDiff1_continuous_s h₃ t).prodMk ((contDiff1_continuous_s h₄ t).prodMk
    ((contDiff1_continuous_deriv_t h₁ t).prodMk ((contDiff1_continuous_deriv_t h₂ t).prodMk
    ((contDiff1_continuous_deriv_t h₃ t).prodMk (contDiff1_continuous_deriv_t h₄ t)))))))

end MotionSmoothness

/-- Continuous spatial configuration and strain-rate slice of `M` on `[0, L]` at time `t`. -/
noncomputable def RodMotion.spatialSlice (M : RodMotion) (L t : ℝ) :
    C(Set.Icc (0 : ℝ) L, SpatialConfigState) where
  toFun s :=
    (M.R s.1 t, (M.R_e s.1 t).1 *ᵥ M.u_d s.1 t, (M.R_e s.1 t).1 *ᵥ M.v_d s.1 t,
     M.u s.1 t, M.v s.1 t, deriv (fun τ ↦ (M.R_e s.1 τ).1 *ᵥ M.u_d s.1 τ) t,
     deriv (fun τ ↦ (M.R_e s.1 τ).1 *ᵥ M.v_d s.1 τ) t,
     deriv (fun τ ↦ M.u s.1 τ) t, deriv (fun τ ↦ M.v s.1 τ) t)
  continuous_toFun := by
    have hR1 := M.contDiff_R.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hRe := contDiff_matMul hR1 (contDiff_matTranspose (M.contDiff_Rd.of_le (by norm_num)))
    have hR : Continuous (fun s : ℝ ↦ M.R s t) :=
      Continuous.subtype_mk (contDiff1_continuous_s hR1 t) (fun s ↦ (M.R s t).2)
    exact (hR.prodMk (continuous_slice4 (contDiff_matMulVec hRe (rodMotion_contDiff1_ud M))
      (contDiff_matMulVec hRe (M.contDiff_vd.of_le (by norm_num)))
      (rodMotion_contDiff1_u M) (M.contDiff_v.of_le (by norm_num)) t)).comp
      continuous_subtype_val

/-- Continuous convected body-frame strain and strain-rate slice of `M` on `[0, L]` at time `t`. -/
noncomputable def RodMotion.convectedSlice (M : RodMotion) (L t : ℝ) :
    C(Set.Icc (0 : ℝ) L, ConvectedConfigState) where
  toFun s :=
    (M.bodyUd s.1 t, M.bodyVd s.1 t, M.bodyU s.1 t, M.bodyV s.1 t,
     deriv (fun τ ↦ M.bodyUd s.1 τ) t, deriv (fun τ ↦ M.bodyVd s.1 τ) t,
     deriv (fun τ ↦ M.bodyU s.1 τ) t, deriv (fun τ ↦ M.bodyV s.1 τ) t)
  continuous_toFun := by
    have hRd1 := M.contDiff_Rd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hR1 := M.contDiff_R.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (continuous_slice4 (contDiff1_frameCoord hRd1 (rodMotion_contDiff1_ud M))
      (contDiff1_frameCoord hRd1 (M.contDiff_vd.of_le (by norm_num)))
      (contDiff1_frameCoord hR1 (rodMotion_contDiff1_u M))
      (contDiff1_frameCoord hR1 (M.contDiff_v.of_le (by norm_num))) t).comp
      continuous_subtype_val

/-- Definition 3.1 for two-parameter rod motions: `M` and `M'` are related by a spatially
uniform time-dependent change of frame `Q : ℝ → SO(3)`. -/
def MotionRelatedByChangeOfFrame (Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (M M' : RodMotion) : Prop :=
  ∀ s t : ℝ, RelatedByChangeOfFrame (Q t)
    (M.v_d s t) (M.R_d s t) (M.v s t) (M.R s t)
    (M'.v_d s t) (M'.R_d s t) (M'.v s t) (M'.R s t)

/-- Definition 3.2 (second part): frame indifference of `ℱ : C([0, L]; Y) → ℝ` under all
`C^2` time-dependent rigid rotations `Q : ℝ → SO(3)`. -/
def IsFrameIndifferentFunctional (L : ℝ)
    (ℱ : C(Set.Icc (0 : ℝ) L, SpatialConfigState) → ℝ) : Prop :=
  ∀ (Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (M M' : RodMotion) (t : ℝ),
    ContDiff ℝ 2 (fun τ : ℝ ↦ (Q τ).1) →
    MotionRelatedByChangeOfFrame Q M M' →
      ℱ (M'.spatialSlice L t) = ℱ (M.spatialSlice L t)

section FunctionalCharacterization

private lemma hasDerivAt_so_s {R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hR : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (R p.1 p.2).1)) (s t : ℝ) :
    HasDerivAt (fun σ ↦ (R σ t).1)
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (1, 0)) s := by
  change HasDerivAt (fun σ (i j : Fin 3) ↦ (R σ t).1 i j)
    (fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (1, 0)) s
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  exact (((contDiff_matrix_iff.mp hR i j).differentiable
    (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

private lemma rodMotion_hasDerivAt_R_s (M : RodMotion) (s t : ℝ) :
    HasDerivAt (fun σ ↦ (M.R σ t).1) (M.dRs s t) s := hasDerivAt_so_s M.contDiff_R s t
private lemma rodMotion_hasDerivAt_Rd_s (M : RodMotion) (s t : ℝ) :
    HasDerivAt (fun σ ↦ (M.R_d σ t).1) (M.dRds s t) s := hasDerivAt_so_s M.contDiff_Rd s t
private lemma rodMotion_hasDerivAt_R_t_entry (M : RodMotion) (s t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ ↦ (M.R s τ).1 i j) (M.dRt s t i j) t :=
  (((contDiff_matrix_iff.mp M.contDiff_R i j).differentiable
    (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
private lemma rodMotion_hasDerivAt_R_t (M : RodMotion) (s t : ℝ) :
    HasDerivAt (fun τ ↦ (M.R s τ).1) (M.dRt s t) t := by
  change HasDerivAt (fun τ (i j : Fin 3) ↦ (M.R s τ).1 i j) (fun i j ↦ M.dRt s t i j) t
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  exact rodMotion_hasDerivAt_R_t_entry M s t i j

private lemma convectedSlice_eq_of_motionRelated
    {Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {M M' : RodMotion} (hrel : MotionRelatedByChangeOfFrame Q M M') (L t : ℝ) :
    M'.convectedSlice L t = M.convectedSlice L t := by
  have hinv : ∀ σ τ,
      M'.bodyUd σ τ = M.bodyUd σ τ ∧ M'.bodyVd σ τ = M.bodyVd σ τ ∧
      M'.bodyU σ τ = M.bodyU σ τ ∧ M'.bodyV σ τ = M.bodyV σ τ := fun σ τ ↦ by
    obtain ⟨h1, h2⟩ := related_darboux_eq (s := σ) (R_d := fun x ↦ M.R_d x τ)
      (R := fun x ↦ M.R x τ) (tilde_R_d := fun x ↦ M'.R_d x τ) (tilde_R := fun x ↦ M'.R x τ)
      (fun x ↦ hrel x τ) (rodMotion_hasDerivAt_Rd_s M σ τ) (rodMotion_hasDerivAt_R_s M σ τ)
      (rodMotion_hasDerivAt_Rd_s M' σ τ) (rodMotion_hasDerivAt_R_s M' σ τ)
    exact related_body_strains_invariant (hrel σ τ) h1 h2
  refine DFunLike.ext _ _ fun ⟨s, _⟩ ↦ ?_
  simp only [RodMotion.convectedSlice, ContinuousMap.coe_mk, Prod.mk.injEq]
  exact ⟨(hinv s t).1, (hinv s t).2.1, (hinv s t).2.2.1, (hinv s t).2.2.2,
    by simp_rw [fun τ ↦ (hinv s τ).1], by simp_rw [fun τ ↦ (hinv s τ).2.1],
    by simp_rw [fun τ ↦ (hinv s τ).2.2.1], by simp_rw [fun τ ↦ (hinv s τ).2.2.2]⟩

private noncomputable def RodMotion.shiftTime (M : RodMotion) (t₁ t₂ : ℝ) : RodMotion :=
  let harg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 + t₁ - t₂)) :=
    contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).sub contDiff_const)
  { v_d := fun s t ↦ M.v_d s (t + t₁ - t₂)
    v := fun s t ↦ M.v s (t + t₁ - t₂)
    R_d := fun s t ↦ M.R_d s (t + t₁ - t₂)
    R := fun s t ↦ M.R s (t + t₁ - t₂)
    contDiff_vd := M.contDiff_vd.comp harg
    contDiff_v := M.contDiff_v.comp harg
    contDiff_Rd := M.contDiff_Rd.comp harg
    contDiff_R := M.contDiff_R.comp harg
    vd_ne_zero := fun s t ↦ M.vd_ne_zero s (t + t₁ - t₂)
    v_ne_zero := fun s t ↦ M.v_ne_zero s (t + t₁ - t₂) }
private lemma shiftTime_u_eq (M : RodMotion) (t₁ t₂ s τ : ℝ) :
    (M.shiftTime t₁ t₂).u s τ = M.u s (τ + t₁ - t₂) ∧
    (M.shiftTime t₁ t₂).u_d s τ = M.u_d s (τ + t₁ - t₂) :=
  ⟨by rw [RodMotion.u, HasDerivAt.unique (rodMotion_hasDerivAt_R_s (M.shiftTime t₁ t₂) s τ)
        (rodMotion_hasDerivAt_R_s M s (τ + t₁ - t₂))]; rfl,
   by rw [RodMotion.u_d, HasDerivAt.unique (rodMotion_hasDerivAt_Rd_s (M.shiftTime t₁ t₂) s τ)
        (rodMotion_hasDerivAt_Rd_s M s (τ + t₁ - t₂))]; rfl⟩
private lemma deriv_shiftTime_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t₁ t₂ : ℝ) : deriv (fun τ ↦ g (τ + t₁ - t₂)) t₂ = deriv g t₁ := by
  rw [show (fun τ : ℝ ↦ g (τ + t₁ - t₂)) = fun τ ↦ g (τ + (t₁ - t₂)) from
    funext fun τ ↦ by ring_nf, deriv_comp_add_const g (t₁ - t₂) t₂]; ring_nf
private lemma spatialSlice_shiftTime (M : RodMotion) (L t₁ t₂ : ℝ) :
    (M.shiftTime t₁ t₂).spatialSlice L t₂ = M.spatialSlice L t₁ := by
  have hu := fun s τ ↦ (shiftTime_u_eq M t₁ t₂ s τ).1
  have hud := fun s τ ↦ (shiftTime_u_eq M t₁ t₂ s τ).2
  have hRe : ∀ s τ, (M.shiftTime t₁ t₂).R_e s τ = M.R_e s (τ + t₁ - t₂) := fun _ _ ↦ rfl
  have ht21 : t₂ + t₁ - t₂ = t₁ := by ring
  refine DFunLike.ext _ _ fun ⟨s, _⟩ ↦ ?_
  simp only [RodMotion.spatialSlice, ContinuousMap.coe_mk, Prod.mk.injEq]
  refine ⟨by simp [RodMotion.shiftTime, ht21], by rw [hRe, hud, ht21],
    by rw [hRe, ht21]; simp [RodMotion.shiftTime, ht21], by simp [hu, ht21],
    by simp [RodMotion.shiftTime, ht21],
    by simp_rw [hRe, hud]; exact deriv_shiftTime_eq (fun τ ↦ (M.R_e s τ).1 *ᵥ M.u_d s τ) t₁ t₂,
    by simp_rw [hRe]; exact deriv_shiftTime_eq (fun τ ↦ (M.R_e s τ).1 *ᵥ M.v_d s τ) t₁ t₂,
    by simp_rw [hu]; exact deriv_shiftTime_eq (fun τ ↦ M.u s τ) t₁ t₂,
    deriv_shiftTime_eq (fun τ ↦ M.v s τ) t₁ t₂⟩
private lemma convectedSlice_shiftTime (M : RodMotion) (L t₁ t₂ : ℝ) :
    (M.shiftTime t₁ t₂).convectedSlice L t₂ = M.convectedSlice L t₁ := by
  have hu := fun s τ ↦ (shiftTime_u_eq M t₁ t₂ s τ).1
  have hud := fun s τ ↦ (shiftTime_u_eq M t₁ t₂ s τ).2
  have ht21 : t₂ + t₁ - t₂ = t₁ := by ring
  refine DFunLike.ext _ _ fun ⟨s, _⟩ ↦ ?_
  simp only [RodMotion.convectedSlice, ContinuousMap.coe_mk, Prod.mk.injEq]
  refine ⟨by rw [RodMotion.bodyUd, RodMotion.bodyUd, hud]; simp [RodMotion.shiftTime, ht21],
    by simp [RodMotion.bodyVd, RodMotion.shiftTime, ht21],
    by rw [RodMotion.bodyU, RodMotion.bodyU, hu]; simp [RodMotion.shiftTime, ht21],
    by simp [RodMotion.bodyV, RodMotion.shiftTime, ht21],
    by simp_rw [RodMotion.bodyUd, hud]
       exact deriv_shiftTime_eq (fun τ ↦ frameCoord (M.R_d s τ) (M.u_d s τ)) t₁ t₂,
    deriv_shiftTime_eq (fun τ ↦ frameCoord (M.R_d s τ) (M.v_d s τ)) t₁ t₂,
    by simp_rw [RodMotion.bodyU, hu]
       exact deriv_shiftTime_eq (fun τ ↦ frameCoord (M.R s τ) (M.u s τ)) t₁ t₂,
    deriv_shiftTime_eq (fun τ ↦ frameCoord (M.R s τ) (M.v s τ)) t₁ t₂⟩
private lemma rodMotion_hasDerivAt_w_s (M : RodMotion) (s₀ t₀ : ℝ) :
    HasDerivAt (fun σ ↦ M.w σ t₀)
      ((M.R s₀ t₀).1 *ᵥ deriv (fun τ ↦ M.bodyU s₀ τ) t₀) s₀ := by
  obtain ⟨dt, h1, h2⟩ :=
    hasDerivAt_space_angularVel_eq (s₀ := s₀) (t₀ := t₀) M.contDiff_R.contDiffAt
  dsimp only at h1 h2; rw [← h1.deriv] at h2; exact h2
private lemma rodMotion_spatial_of_convected (M : RodMotion) (s t : ℝ) :
    (M.R_e s t).1 *ᵥ M.u_d s t = (M.R s t).1 *ᵥ M.bodyUd s t ∧
    (M.R_e s t).1 *ᵥ M.v_d s t = (M.R s t).1 *ᵥ M.bodyVd s t ∧
    M.u s t = (M.R s t).1 *ᵥ M.bodyU s t ∧
    M.v s t = (M.R s t).1 *ᵥ M.bodyV s t :=
  ⟨by rw [RodMotion.bodyUd, RodMotion.R_e, ← frameCoord_elasticRot_mulVec, mulVec_frameCoord],
   by rw [RodMotion.bodyVd, RodMotion.R_e, ← frameCoord_elasticRot_mulVec, mulVec_frameCoord],
   (mulVec_frameCoord (M.R s t) (M.u s t)).symm, (mulVec_frameCoord (M.R s t) (M.v s t)).symm⟩
private lemma rodMotion_deriv_spatial_rates (M : RodMotion) (s t : ℝ) :
    deriv (fun τ ↦ (M.R_e s τ).1 *ᵥ M.u_d s τ) t =
      (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyUd s τ) t +
        M.w s t ⨯₃ ((M.R_e s t).1 *ᵥ M.u_d s t) ∧
    deriv (fun τ ↦ (M.R_e s τ).1 *ᵥ M.v_d s τ) t =
      (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyVd s τ) t +
        M.w s t ⨯₃ ((M.R_e s t).1 *ᵥ M.v_d s t) ∧
    deriv (fun τ ↦ M.u s τ) t =
      (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyU s τ) t + M.w s t ⨯₃ M.u s t ∧
    deriv (fun τ ↦ M.v s τ) t =
      (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyV s τ) t + M.w s t ⨯₃ M.v s t := by
  have hR := rodMotion_hasDerivAt_R_t M s t
  have step : ∀ (R₀ : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (z : ℝ → ℝ → Fin 3 → ℝ) (y : ℝ → Fin 3 → ℝ),
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (R₀ p.1 p.2).1) →
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ z p.1 p.2) →
      (∀ τ, (M.R s τ).1 *ᵥ frameCoord (R₀ s τ) (z s τ) = y τ) →
      deriv y t = (M.R s t).1 *ᵥ deriv (fun τ ↦ frameCoord (R₀ s τ) (z s τ)) t +
        M.w s t ⨯₃ y t := by
    intro R₀ z y hR₀ hz hy
    have hc := hasDerivAt_tangent_convected hR
      (contDiff1_hasDerivAt_deriv_t (contDiff1_frameCoord hR₀ hz) s t)
    rw [show (fun τ ↦ (M.R s τ).1 *ᵥ frameCoord (R₀ s τ) (z s τ)) = y from
      funext hy, hy t] at hc
    exact hc.deriv
  have hRd1 := M.contDiff_Rd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hR1 := M.contDiff_R.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  exact ⟨step M.R_d M.u_d _ hRd1 (rodMotion_contDiff1_ud M)
      fun τ ↦ (rodMotion_spatial_of_convected M s τ).1.symm,
    step M.R_d M.v_d _ hRd1 (M.contDiff_vd.of_le (by norm_num))
      fun τ ↦ (rodMotion_spatial_of_convected M s τ).2.1.symm,
    step M.R M.u _ hR1 (rodMotion_contDiff1_u M)
      fun τ ↦ (rodMotion_spatial_of_convected M s τ).2.2.1.symm,
    step M.R M.v _ hR1 (M.contDiff_v.of_le (by norm_num))
      fun τ ↦ (rodMotion_spatial_of_convected M s τ).2.2.2.symm⟩
private noncomputable def rodTransformMotion
    (Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : ContDiff ℝ 2 (fun τ : ℝ ↦ (Q τ).1)) (M : RodMotion) : RodMotion where
  v_d := fun s t ↦ (Q t).1 *ᵥ M.v_d s t
  v := fun s t ↦ (Q t).1 *ᵥ M.v s t
  R_d := fun s t ↦ Q t * M.R_d s t
  R := fun s t ↦ Q t * M.R s t
  contDiff_vd := contDiff_matMulVec (hQ.comp contDiff_snd) M.contDiff_vd
  contDiff_v := contDiff_matMulVec (hQ.comp contDiff_snd) M.contDiff_v
  contDiff_Rd := contDiff_matMul (hQ.comp contDiff_snd) M.contDiff_Rd
  contDiff_R := contDiff_matMul (hQ.comp contDiff_snd) M.contDiff_R
  vd_ne_zero := fun s t ↦ so3_mulVec_ne_zero (Q t) (M.vd_ne_zero s t)
  v_ne_zero := fun s t ↦ so3_mulVec_ne_zero (Q t) (M.v_ne_zero s t)

private lemma rodTransformMotion_w_zero (M₁ M₂ : RodMotion) (t₁ t₂ : ℝ) :
    let Q₀ := M₂.R 0 t₂ * (M₁.R 0 t₁)⁻¹
    let ω := M₂.w 0 t₂ - Q₀.1 *ᵥ M₁.w 0 t₁
    let Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun t ↦ expCrossSO3 ω (t - t₂) * Q₀
    (rodTransformMotion Q (contDiff_expCrossSO3_mul ω Q₀ t₂) (M₁.shiftTime t₁ t₂)).w 0 t₂ =
      M₂.w 0 t₂ := by
  intro Q₀ ω Q
  let M₁sh := M₁.shiftTime t₁ t₂
  let M' := rodTransformMotion Q (contDiff_expCrossSO3_mul ω Q₀ t₂) M₁sh
  have hQ2 : Q t₂ = Q₀ := by
    change expCrossSO3 ω (t₂ - t₂) * Q₀ = Q₀; rw [sub_self, expCrossSO3_zero, one_mul]
  have hdQ : HasDerivAt (fun τ ↦ (Q τ).1) (TauCeti.crossProductMatrix ℝ ω * Q₀.1) t₂ := by
    change HasDerivAt (fun τ (i j : Fin 3) ↦ (expCrossSO3 ω (τ - t₂) * Q₀).1 i j)
      (fun i j ↦ (TauCeti.crossProductMatrix ℝ ω * Q₀.1) i j) t₂
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    exact hasDerivAt_expCrossSO3_mul_entry ω Q₀ t₂ i j
  have hM1sh_dRt : M₁sh.dRt 0 t₂ = M₁.dRt 0 t₁ := by
    ext i j
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ + (t₁ - t₂)) 1 t₂ := by
      simpa using (hasDerivAt_id t₂).add_const (t₁ - t₂)
    have hc := (rodMotion_hasDerivAt_R_t_entry M₁ 0 (t₂ + (t₁ - t₂)) i j).comp
      (h := fun τ : ℝ ↦ τ + (t₁ - t₂)) t₂ hsub
    change HasDerivAt (fun τ ↦ (M₁.R 0 (τ + (t₁ - t₂))).1 i j)
      (M₁.dRt 0 (t₂ + (t₁ - t₂)) i j * 1) t₂ at hc
    rw [show t₂ + (t₁ - t₂) = t₁ by ring, mul_one] at hc
    exact HasDerivAt.unique (rodMotion_hasDerivAt_R_t_entry M₁sh 0 t₂ i j)
      (by simpa [M₁sh, RodMotion.shiftTime, add_sub_assoc] using hc)
  have hM1sh_w : M₁sh.w 0 t₂ = M₁.w 0 t₁ := by
    have ht21 : t₂ + t₁ - t₂ = t₁ := by ring
    rw [RodMotion.w, hM1sh_dRt]; simp [M₁sh, RodMotion.shiftTime, ht21, RodMotion.w]
  have hdRt' : M'.dRt 0 t₂ =
      (TauCeti.crossProductMatrix ℝ ω * Q₀.1) * (M₁sh.R 0 t₂).1 + Q₀.1 * M₁sh.dRt 0 t₂ := by
    have h2 := hasDerivAt_matrix_mul hdQ (rodMotion_hasDerivAt_R_t M₁sh 0 t₂)
    rw [hQ2] at h2; exact HasDerivAt.unique (rodMotion_hasDerivAt_R_t M' 0 t₂) h2
  have hskew1 := hasDerivAt_so3_mul_transpose_skew (rodMotion_hasDerivAt_R_t M₁sh 0 t₂)
  have h1 : ((TauCeti.crossProductMatrix ℝ ω * Q₀.1) * (M₁sh.R 0 t₂).1) *
      ((M₁sh.R 0 t₂).1ᵀ * Q₀.1ᵀ) = TauCeti.crossProductMatrix ℝ ω :=
    calc ((TauCeti.crossProductMatrix ℝ ω * Q₀.1) * (M₁sh.R 0 t₂).1) *
          ((M₁sh.R 0 t₂).1ᵀ * Q₀.1ᵀ)
        = TauCeti.crossProductMatrix ℝ ω *
            (Q₀.1 * ((M₁sh.R 0 t₂).1 * (M₁sh.R 0 t₂).1ᵀ) * Q₀.1ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = TauCeti.crossProductMatrix ℝ ω := by
          rw [specialOrthogonal_mul_transpose, Matrix.mul_one,
            specialOrthogonal_mul_transpose, Matrix.mul_one]
  have hmat : M'.dRt 0 t₂ * (M'.R 0 t₂).1ᵀ =
      TauCeti.crossProductMatrix ℝ ω +
        Q₀.1 * (M₁sh.dRt 0 t₂ * (M₁sh.R 0 t₂).1ᵀ) * Q₀.1ᵀ := by
    rw [hdRt', show (M'.R 0 t₂).1 = Q₀.1 * (M₁sh.R 0 t₂).1 by
        simp [M', rodTransformMotion, hQ2, Submonoid.coe_mul],
      Matrix.transpose_mul, Matrix.add_mul, h1,
      show (Q₀.1 * M₁sh.dRt 0 t₂) * ((M₁sh.R 0 t₂).1ᵀ * Q₀.1ᵀ) =
        Q₀.1 * (M₁sh.dRt 0 t₂ * (M₁sh.R 0 t₂).1ᵀ) * Q₀.1ᵀ by simp only [Matrix.mul_assoc]]
  change rotAxialDeriv (M'.R 0 t₂) (M'.dRt 0 t₂) = M₂.w 0 t₂
  rw [rotAxialDeriv_def, hmat, show ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      axialVector (A + B) = axialVector A + axialVector B from fun A B ↦ by
      ext i; fin_cases i <;> rfl,
    axialVector_crossProductMatrix, axialVector_conj_of_mem_so3 hskew1]
  change ω + Q₀.1 *ᵥ M₁sh.w 0 t₂ = M₂.w 0 t₂
  rw [hM1sh_w]; simp [ω]

end FunctionalCharacterization

/-- Proposition 3.3 (`\label{p:change}`, second part): a continuous-slice functional
`ℱ : C([0, L]; Y) → ℝ` is frame indifferent iff it factors through `C([0, L]; \mathscr{Y})`. -/
theorem prop_change_functional {L : ℝ} (hL : 0 ≤ L)
    (ℱ : C(Set.Icc (0 : ℝ) L, SpatialConfigState) → ℝ) :
    IsFrameIndifferentFunctional L ℱ ↔
      ∃ ℱ_hat : C(Set.Icc (0 : ℝ) L, ConvectedConfigState) → ℝ,
        ∀ (M : RodMotion) (t : ℝ),
          ℱ (M.spatialSlice L t) = ℱ_hat (M.convectedSlice L t) := by
  constructor
  · intro hfi
    have hfactor : ∀ (M₁ M₂ : RodMotion) (t₁ t₂ : ℝ),
        M₁.convectedSlice L t₁ = M₂.convectedSlice L t₂ →
        ℱ (M₁.spatialSlice L t₁) = ℱ (M₂.spatialSlice L t₂) := by
      intro M₁ M₂ t₁ t₂ hslice
      let Q₀ := M₂.R 0 t₂ * (M₁.R 0 t₁)⁻¹
      let ω := M₂.w 0 t₂ - Q₀.1 *ᵥ M₁.w 0 t₁
      let Q : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
        fun t ↦ expCrossSO3 ω (t - t₂) * Q₀
      have hQ_c2 := contDiff_expCrossSO3_mul ω Q₀ t₂
      let M₁sh := M₁.shiftTime t₁ t₂
      let M' := rodTransformMotion Q hQ_c2 M₁sh
      have hrel : MotionRelatedByChangeOfFrame Q M₁sh M' :=
        fun s t ↦ relatedByChangeOfFrame_self (Q t) (M₁sh.R_d s t) (M₁sh.R s t)
          (M₁sh.v_d s t) (M₁sh.v s t)
      have hslice' : M'.convectedSlice L t₂ = M₂.convectedSlice L t₂ := by
        rw [convectedSlice_eq_of_motionRelated hrel L t₂, convectedSlice_shiftTime, hslice]
      have hconv_pt : ∀ s ∈ Set.Icc (0 : ℝ) L,
          M'.bodyUd s t₂ = M₂.bodyUd s t₂ ∧ M'.bodyVd s t₂ = M₂.bodyVd s t₂ ∧
          M'.bodyU s t₂ = M₂.bodyU s t₂ ∧ M'.bodyV s t₂ = M₂.bodyV s t₂ ∧
          deriv (fun τ ↦ M'.bodyUd s τ) t₂ = deriv (fun τ ↦ M₂.bodyUd s τ) t₂ ∧
          deriv (fun τ ↦ M'.bodyVd s τ) t₂ = deriv (fun τ ↦ M₂.bodyVd s τ) t₂ ∧
          deriv (fun τ ↦ M'.bodyU s τ) t₂ = deriv (fun τ ↦ M₂.bodyU s τ) t₂ ∧
          deriv (fun τ ↦ M'.bodyV s τ) t₂ = deriv (fun τ ↦ M₂.bodyV s τ) t₂ := fun s hs ↦ by
        simpa [RodMotion.convectedSlice] using congrFun (congrArg DFunLike.coe hslice') ⟨s, hs⟩
      have hR0 : M'.R 0 t₂ = M₂.R 0 t₂ := by
        have ht21 : t₂ + t₁ - t₂ = t₁ := by ring
        change expCrossSO3 ω (t₂ - t₂) * Q₀ * M₁.R 0 (t₂ + t₁ - t₂) = M₂.R 0 t₂
        rw [sub_self, expCrossSO3_zero, one_mul, ht21]; simp [Q₀, mul_assoc]
      have hR_eq : ∀ s ∈ Set.Icc (0 : ℝ) L, M'.R s t₂ = M₂.R s t₂ :=
        eq_of_frameCoord_rotAxialDeriv_eq hL (fun s _ ↦ rodMotion_hasDerivAt_R_s M' s t₂)
          (fun s _ ↦ rodMotion_hasDerivAt_R_s M₂ s t₂) hR0 (fun s hs ↦ (hconv_pt s hs).2.2.1)
      have hw_eq : ∀ s ∈ Set.Icc (0 : ℝ) L, M'.w s t₂ = M₂.w s t₂ :=
        eq_of_rot_eq_hasDerivAt_angularVel_eq hL (rodTransformMotion_w_zero M₁ M₂ t₁ t₂)
          (fun s hs ↦ by
            have h1 := rodMotion_hasDerivAt_w_s M' s t₂
            rwa [hR_eq s hs, (hconv_pt s hs).2.2.2.2.2.2.1] at h1)
          (fun s _ ↦ rodMotion_hasDerivAt_w_s M₂ s t₂)
      have hspatial_eq : M'.spatialSlice L t₂ = M₂.spatialSlice L t₂ := by
        refine DFunLike.ext _ _ fun ⟨s, hs⟩ ↦ ?_
        simp only [RodMotion.spatialSlice, ContinuousMap.coe_mk, Prod.mk.injEq]
        obtain ⟨sp1', sp2', sp3', sp4'⟩ := rodMotion_spatial_of_convected M' s t₂
        obtain ⟨sp1₂, sp2₂, sp3₂, sp4₂⟩ := rodMotion_spatial_of_convected M₂ s t₂
        obtain ⟨dr1', dr2', dr3', dr4'⟩ := rodMotion_deriv_spatial_rates M' s t₂
        obtain ⟨dr1₂, dr2₂, dr3₂, dr4₂⟩ := rodMotion_deriv_spatial_rates M₂ s t₂
        have h1 : (M'.R_e s t₂).1 *ᵥ M'.u_d s t₂ = (M₂.R_e s t₂).1 *ᵥ M₂.u_d s t₂ := by
          rw [sp1', sp1₂, hR_eq s hs, (hconv_pt s hs).1]
        have h2 : (M'.R_e s t₂).1 *ᵥ M'.v_d s t₂ = (M₂.R_e s t₂).1 *ᵥ M₂.v_d s t₂ := by
          rw [sp2', sp2₂, hR_eq s hs, (hconv_pt s hs).2.1]
        have h3 : M'.u s t₂ = M₂.u s t₂ := by rw [sp3', sp3₂, hR_eq s hs, (hconv_pt s hs).2.2.1]
        have h4 : M'.v s t₂ = M₂.v s t₂ := by rw [sp4', sp4₂, hR_eq s hs, (hconv_pt s hs).2.2.2.1]
        exact ⟨hR_eq s hs, h1, h2, h3, h4,
          by rw [dr1', dr1₂, hR_eq s hs, (hconv_pt s hs).2.2.2.2.1, hw_eq s hs, h1],
          by rw [dr2', dr2₂, hR_eq s hs, (hconv_pt s hs).2.2.2.2.2.1, hw_eq s hs, h2],
          by rw [dr3', dr3₂, hR_eq s hs, (hconv_pt s hs).2.2.2.2.2.2.1, hw_eq s hs, h3],
          by rw [dr4', dr4₂, hR_eq s hs, (hconv_pt s hs).2.2.2.2.2.2.2, hw_eq s hs, h4]⟩
      rw [← hspatial_eq, hfi Q M₁sh M' t₂ hQ_c2 hrel, spatialSlice_shiftTime]
    classical
    refine ⟨fun c ↦ if hc : ∃ p : RodMotion × ℝ, p.1.convectedSlice L p.2 = c
        then ℱ (hc.choose.1.spatialSlice L hc.choose.2) else 0, fun M t ↦ ?_⟩
    have hex : ∃ p : RodMotion × ℝ, p.1.convectedSlice L p.2 = M.convectedSlice L t := ⟨(M, t), rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (hfactor hex.choose.1 M hex.choose.2 t hex.choose_spec).symm
  · rintro ⟨ℱ_hat, hrep⟩ Q M M' t _ hrel
    rw [hrep M' t, hrep M t, convectedSlice_eq_of_motionRelated hrel L t]

/-! ### Natural configuration equilibrium condition (Section 3.3) -/

/-- Continuous linear functional `h ↦ w ⬝ᵥ h` on `Fin 3 → ℝ`. -/
noncomputable def dotProductCLM (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ w ⬝ᵥ h, map_add' := dotProduct_add w
      map_smul' := fun c h ↦ by simp [dotProduct_smul] }
@[simp]
lemma dotProductCLM_apply (w h : Fin 3 → ℝ) : dotProductCLM w h = w ⬝ᵥ h := rfl
/-- Gradient vector in `ℝ³` representing `L : (Fin 3 → ℝ) →L[ℝ] ℝ`: `(gradVec L)_i = L e_i`. -/
def gradVec (L : (Fin 3 → ℝ) →L[ℝ] ℝ) : Fin 3 → ℝ := fun i ↦ L (stdBasis i)
@[simp]
lemma gradVec_apply (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) : gradVec L i = L (stdBasis i) := rfl
/-- Pairing `gradVec L` with `h : Fin 3 → ℝ` evaluates `L h`. -/
lemma gradVec_dotProduct (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (h : Fin 3 → ℝ) :
    gradVec L ⬝ᵥ h = L h := by
  have hh : h = ∑ i : Fin 3, h i • stdBasis i := by ext j; fin_cases j <;> simp
  conv_rhs => rw [hh, map_sum]
  simp [dotProduct, Fin.sum_univ_three, map_smul, smul_eq_mul, mul_comm]
@[simp]
lemma gradVec_dotProductCLM (w : Fin 3 → ℝ) : gradVec (dotProductCLM w) = w := by
  ext i; fin_cases i <;> simp [dotProduct]
/-- A continuous linear functional `L : (Fin 3 → ℝ) →L[ℝ] ℝ` vanishes iff `gradVec L = 0`. -/
@[simp]
lemma gradVec_eq_zero_iff (L : (Fin 3 → ℝ) →L[ℝ] ℝ) : gradVec L = 0 ↔ L = 0 :=
  ⟨fun hL ↦ ContinuousLinearMap.ext fun h ↦ by
      rw [← gradVec_dotProduct L h, hL, zero_dotProduct, zero_apply],
   by rintro rfl; ext i; simp⟩

/-- Assumption 3.4 (`ass:natural`): `ψ(𝔲_d, 𝔳_d, 𝔲, 𝔳)` models a *natural configuration*
`(𝔲_d, 𝔳_d)` if its partial Fréchet derivatives in `(𝔲, 𝔳)` vanish at `(𝔲_d, 𝔳_d)`. -/
def IsNaturalConfigEnergy
    (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (u_d v_d : Fin 3 → ℝ),
    fderiv ℝ (fun u ↦ ψ u_d v_d u v_d) u_d = 0 ∧ fderiv ℝ (fun v ↦ ψ u_d v_d u_d v) v_d = 0

/-- Equation `(3.37)`: Assumption 3.4 is equivalent to vanishing contact couple and contact force
when the rod is at rest in the natural configuration. -/
theorem natural_config_iff_stress_free_at_rest
    (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    IsNaturalConfigEnergy ψ ↔
      ∀ (u_d v_d u v dt_u dt_v : Fin 3 → ℝ),
        dt_u = 0 → dt_v = 0 → u = u_d → v = v_d →
          gradVec (fderiv ℝ (fun u' ↦ ψ u_d v_d u' v) u) + M *ᵥ dt_u = 0 ∧
          gradVec (fderiv ℝ (fun v' ↦ ψ u_d v_d u v') v) + N *ᵥ dt_v = 0 :=
  ⟨fun hnat u_d v_d u v dt_u dt_v hdu hdv hu hv ↦ by
      rw [hdu, hdv, hu, hv, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero,
        gradVec_eq_zero_iff, gradVec_eq_zero_iff]
      exact hnat u_d v_d,
   fun hrest u_d v_d ↦ by
      simpa [Matrix.mulVec_zero, gradVec_eq_zero_iff] using
        hrest u_d v_d u_d v_d 0 0 rfl rfl rfl rfl⟩

/-- Equation `(3.38)`: the quadratic Helmholtz free energy
`ψ = (1/2) (𝔲 - 𝔲_d) · A (𝔲 - 𝔲_d) + (1/2) (𝔳 - 𝔳_d) · B (𝔳 - 𝔳_d) + ψ̂_d(𝔲_d, 𝔳_d)`. -/
noncomputable def quadraticFreeEnergy (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (u_d v_d u v : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((u - u_d) ⬝ᵥ (A *ᵥ (u - u_d))) +
    (1 / 2 : ℝ) * ((v - v_d) ⬝ᵥ (B *ᵥ (v - v_d))) + psi_d u_d v_d

lemma quadraticFreeEnergy_def (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (u_d v_d u v : Fin 3 → ℝ) :
    quadraticFreeEnergy A B psi_d u_d v_d u v =
      (1 / 2 : ℝ) * ((u - u_d) ⬝ᵥ (A *ᵥ (u - u_d))) +
        (1 / 2 : ℝ) * ((v - v_d) ⬝ᵥ (B *ᵥ (v - v_d))) + psi_d u_d v_d := rfl

private lemma hasFDerivAt_symm_quad {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (x₀ : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)))
      (dotProductCLM (M *ᵥ x₀)) x₀ := by
  let p (k : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  let term (i j : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℝ ↦ M i j * (x i * x j))
      (M i j • (x₀ i • p j + x₀ j • p i)) x₀ :=
    ((p i).hasFDerivAt.mul (p j).hasFDerivAt).const_mul (M i j)
  rw [show (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x))) = fun x : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * ((M 0 0 * (x 0 * x 0) + M 0 1 * (x 0 * x 1) + M 0 2 * (x 0 * x 2)) +
        (M 1 0 * (x 1 * x 0) + M 1 1 * (x 1 * x 1) + M 1 2 * (x 1 * x 2)) +
        (M 2 0 * (x 2 * x 0) + M 2 1 * (x 2 * x 1) + M 2 2 * (x 2 * x 2))) from
    funext fun x ↦ by simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring]
  have hsum := ((((((term 0 0).fun_add (term 0 1)).fun_add (term 0 2)).fun_add
    (((term 1 0).fun_add (term 1 1)).fun_add (term 1 2))).fun_add
    (((term 2 0).fun_add (term 2 1)).fun_add (term 2 2))))
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [dotProductCLM_apply, smul_apply, add_apply, p, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have h01 : M 1 0 = M 0 1 := congrFun (congrFun hM.eq 0) 1
  have h02 : M 2 0 = M 0 2 := congrFun (congrFun hM.eq 0) 2
  have h12 : M 2 1 = M 1 2 := congrFun (congrFun hM.eq 1) 2
  rw [h01, h02, h12]; ring

/-- For symmetric matrices `A, B`, the directional derivative of `quadraticFreeEnergy` with
respect to `(u, v)` has gradients `A (u - u_d)` and `B (v - v_d)`. -/
theorem hasFDerivAt_quadraticFreeEnergy_uv {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (u_d v_d u₀ v₀ : Fin 3 → ℝ) :
    HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ quadraticFreeEnergy A B psi_d u_d v_d p.1 p.2)
      ((dotProductCLM (A *ᵥ (u₀ - u_d))).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
        (dotProductCLM (B *ᵥ (v₀ - v_d))).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))
      (u₀, v₀) := by
  exact (((hasFDerivAt_symm_quad (M := A) hA (u₀ - u_d)).comp (u₀, v₀)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u₀, v₀))).sub_const u_d)).add
    ((hasFDerivAt_symm_quad (M := B) hB (v₀ - v_d)).comp (u₀, v₀)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u₀, v₀))).sub_const v_d))).add_const (psi_d u_d v_d)

/-- The quadratic free energy `(3.38)` satisfies Assumption 3.4 (`ass:natural`). -/
theorem quadraticFreeEnergy_isNaturalConfigEnergy
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (psi_d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsNaturalConfigEnergy (quadraticFreeEnergy A B psi_d) := by
  intro u_d v_d
  have huv := hasFDerivAt_quadraticFreeEnergy_uv hA hB psi_d u_d v_d u_d v_d
  have hzero : ((dotProductCLM (A *ᵥ (u_d - u_d))).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
      (dotProductCLM (B *ᵥ (v_d - v_d))).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) = 0 :=
    ContinuousLinearMap.ext fun x ↦ by simp
  rw [hzero] at huv
  refine ⟨?_, ?_⟩
  · have hu := huv.comp u_d ((hasFDerivAt_id u_d).prodMk (hasFDerivAt_const (𝕜 := ℝ) v_d u_d))
    rw [ContinuousLinearMap.zero_comp] at hu; exact hu.fderiv
  · have hv := huv.comp v_d ((hasFDerivAt_const (𝕜 := ℝ) u_d v_d).prodMk (hasFDerivAt_id v_d))
    rw [ContinuousLinearMap.zero_comp] at hv; exact hv.fderiv

end Papers.arxiv_2304_04633
