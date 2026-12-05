module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.MomentsAndJinXin
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chapman--Enskog Expansion, Bouchut Symmetrizability, and Collision Calibration

Formalizes Section 2.2 (nondimensionalization, Knudsen number, and BGK Chapman--Enskog Eq. (5)),
Appendix A, and Section 3.2 (collision-matrix and regularized
Chapman--Enskog expansions, calibration , Bouchut Theorem 2.7
symmetrizability and invertibility of `J_Λ - J_f`, diffusive Knudsen estimate ,
and high-order moments cascade ) of Wissocq and Abgrall
(`arXiv:2312.16323`), strictly under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Section 2.2 (`main.tex:320-346`): `knudsenNumber`, `dimlessTime`, `dimlessSpace`, `dimlessVel`,
    `nondimLinearMap`, `kinetic_nondimensionalize_{hasFDerivAt,eq_iff,pde_iff}`, `bgkDiffTensor`,
    `bgkDiffFlux`, `bgk_chapmanEnskog_{exact,isBigO}`.
  - Appendix A (, `main.tex:1838-1868`): `bgk_macroscopic_conservation`,
    `bgk_macroscopic_conservation_hasFDerivAt`, `bgk_chapman_inversion_iff`,
    `firstOrderBlock_expansion_exact`, `bgk_flux_expansion_{exact,pde_exact,isBigO}`.
  - Section 3.2 (`main.tex:627-787`): `isUnit_collisionMatrix`,
    `collisionMatrix_chapman_inversion_iff`, `firstOrderBlock_{chapman,regChapman}_eq`,
    `{collisionMatrix,regCollisionInv}_flux_expansion_exact`,
    `collisionMatrix_chapmanEnskog_{exact,isBigO}`, `collision{,Inv_}calibration_iff`; Bouchut
    Theorem 2.7 (`maxwellianBlock`,
    `sum_maxwellianBlock_eq_one`, `sum_vel_smul_maxwellianBlock_eq_fluxJacobian`,
    `bouchut_{quadratic_form,symm,posSemidef,posDef,isUnit}`, sharpness counterexamples);
    Eq. (38) (`diffusiveKnudsenEstimate` and scaling/monotonicity/smallness); Eq. (39)
    (`highMoment_cascade_{eq,hasFDerivAt}`); Definition 3
    (`highMoment_regCollisionInv_{eq,eq_zero}`, `regCollisionInv_not_isUnit`); non-vacuity
    (`chapmanEnskog_nonvacuous`).

## Formalization Notes

None in this module.
-/

public section

open Matrix Asymptotics Filter
open scoped Kronecker Topology

namespace Papers.arxiv_2312_16323

/-! ### 1. Nondimensionalization and Knudsen Number -/

section Nondimensionalization
/-- Knudsen number `‖Λ‖ τ / ℓ` comparing relaxation time to kinetic transit time. -/
noncomputable def knudsenNumber (normLambda τ ℓ : ℝ) : ℝ := normLambda * τ / ℓ
lemma knudsenNumber_def (a b c : ℝ) : knudsenNumber a b c = a * b / c := by rfl
@[simp, grind =] lemma knudsenNumber_apply (a b c : ℝ) : knudsenNumber a b c = a * b / c := by rfl
/-- Dimensionless time coordinate `‖Λ‖ t / ℓ`. -/
noncomputable def dimlessTime (normLambda ℓ t : ℝ) : ℝ := normLambda * t / ℓ
lemma dimlessTime_def (a b c : ℝ) : dimlessTime a b c = a * c / b := by rfl
@[simp, grind =] lemma dimlessTime_apply (a b c : ℝ) : dimlessTime a b c = a * c / b := by rfl
/-- Dimensionless spatial coordinate `ℓ⁻¹ • x`. -/
noncomputable def dimlessSpace {d : ℕ} (ℓ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := ℓ⁻¹ • x
lemma dimlessSpace_def {d : ℕ} (ℓ : ℝ) (x : Fin d → ℝ) : dimlessSpace ℓ x = ℓ⁻¹ • x := by rfl
@[simp, grind =] lemma dimlessSpace_apply {d : ℕ} (ℓ : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    dimlessSpace ℓ x i = ℓ⁻¹ * x i := by rfl
/-- Dimensionless kinetic velocity `vel / ‖Λ‖`. -/
noncomputable def dimlessVel {k : ℕ} (normLambda : ℝ) (vel : Fin k → ℝ) : Fin k → ℝ :=
  fun w ↦ vel w / normLambda
lemma dimlessVel_def {k : ℕ} (a : ℝ) (v : Fin k → ℝ) : dimlessVel a v = fun w ↦ v w / a := by rfl
@[simp, grind =] lemma dimlessVel_apply {k : ℕ} (a : ℝ) (v : Fin k → ℝ) (w : Fin k) :
    dimlessVel a v w = v w / a := by rfl
/-- Spacetime rescaling map `(t, x) ↦ (‖Λ‖ t / ℓ, ℓ⁻¹ • x)` as a continuous linear map. -/
noncomputable def nondimLinearMap (d : ℕ) (normLambda ℓ : ℝ) :
    ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) :=
  ((normLambda / ℓ) • ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).prod
    (ℓ⁻¹ • ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
lemma nondimLinearMap_def (d : ℕ) (normLambda ℓ : ℝ) :
    nondimLinearMap d normLambda ℓ =
      ((normLambda / ℓ) • ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).prod
        (ℓ⁻¹ • ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)) := by rfl
@[simp, grind =] lemma nondimLinearMap_apply (d : ℕ) (normLambda ℓ : ℝ) (tx : ℝ × (Fin d → ℝ)) :
    nondimLinearMap d normLambda ℓ tx = (dimlessTime normLambda ℓ tx.1, dimlessSpace ℓ tx.2) := by
  ext <;> simp [nondimLinearMap_def, dimlessTime_apply]; ring
private theorem kineticVelMatrix_dimlessVel {k : ℕ} (p : ℕ) (normLambda : ℝ) (vel : Fin k → ℝ) :
    kineticVelMatrix p (dimlessVel normLambda vel) = normLambda⁻¹ • kineticVelMatrix p vel := by
  ext ⟨w₁, r₁⟩ ⟨w₂, r₂⟩
  simp only [kineticVelMatrix_apply, Matrix.smul_apply, smul_eq_mul, dimlessVel_apply]
  split_ifs <;> ring

/-- Spacetime chain rule relating derivatives of `F` and its dimensionless counterpart `F*`
under rescaled time `‖Λ‖ t / ℓ` and space `ℓ⁻¹ • x`. -/
theorem kinetic_nondimensionalize_hasFDerivAt {d k p : ℕ} (normLambda ℓ : ℝ)
    {Fstar : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ}
    {DFstar : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)} {t : ℝ} {x : Fin d → ℝ}
    (hDFstar : HasFDerivAt Fstar DFstar (dimlessTime normLambda ℓ t, dimlessSpace ℓ x)) :
    let F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ :=
      fun tx ↦ Fstar (dimlessTime normLambda ℓ tx.1, dimlessSpace ℓ tx.2)
    let DF := DFstar.comp (nondimLinearMap d normLambda ℓ)
    HasFDerivAt F DF (t, x) ∧ DF (1, 0) = (normLambda / ℓ) • DFstar (1, 0) ∧
      ∀ i : Fin d, DF (0, Pi.single i 1) = ℓ⁻¹ • DFstar (0, Pi.single i 1) := by
  intro F DF; refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [← nondimLinearMap_apply d normLambda ℓ (t, x)] at hDFstar
    convert hDFstar.comp (t, x) (nondimLinearMap d normLambda ℓ).hasFDerivAt using 1
    ext tx; simp [F, nondimLinearMap_apply]
  · rw [ContinuousLinearMap.comp_apply, show nondimLinearMap d normLambda ℓ (1, (0 : Fin d → ℝ)) =
      (normLambda / ℓ) • ((1 : ℝ), (0 : Fin d → ℝ)) by ext <;> simp [nondimLinearMap_def], map_smul]
  · rw [ContinuousLinearMap.comp_apply, show nondimLinearMap d normLambda ℓ
      ((0 : ℝ), Pi.single i (1 : ℝ)) = ℓ⁻¹ • ((0 : ℝ), Pi.single i (1 : ℝ)) by
        ext <;> simp [nondimLinearMap_def], map_smul]

section NondimEquiv
variable {d k p : ℕ} {vel : Fin d → Fin k → ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
  {normLambda τ ℓ ε : ℝ} (hΛ : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hτ : τ ≠ 0)
  (hε : ε = knudsenNumber normLambda τ ℓ)
include hΛ hℓ hτ hε

/-- Exact algebraic equivalence between the dimensional relaxation-time BGK equation, the
Knudsen-rescaled dimensional equation, and the dimensionless BGK equation at a point. -/
theorem kinetic_nondimensionalize_eq_iff
    {F F_t Fstar_t : Fin k × Fin p → ℝ} {F_x Fstar_x : Fin d → Fin k × Fin p → ℝ}
    (hFt : F_t = (normLambda / ℓ) • Fstar_t) (hFx : ∀ i : Fin d, F_x i = ℓ⁻¹ • Fstar_x i) :
    ((F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
        τ⁻¹ • (M (kineticProjector k p *ᵥ F) - F)) ↔
      (F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
        (normLambda / ℓ) • (ε⁻¹ • (M (kineticProjector k p *ᵥ F) - F)))) ∧
    ((F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
        (normLambda / ℓ) • (ε⁻¹ • (M (kineticProjector k p *ᵥ F) - F))) ↔
      (Fstar_t + ∑ i : Fin d, kineticVelMatrix p (dimlessVel normLambda (vel i)) *ᵥ Fstar_x i =
        ε⁻¹ • (M (kineticProjector k p *ᵥ F) - F))) := by
  have hLHS : F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i = (normLambda / ℓ) •
      (Fstar_t + ∑ i : Fin d, kineticVelMatrix p (dimlessVel normLambda (vel i)) *ᵥ Fstar_x i) := by
    rw [smul_add, Finset.smul_sum, ← hFt]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hFx i, kineticVelMatrix_dimlessVel, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext wr; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hΛ, hℓ]
  exact ⟨by rw [smul_smul, show (normLambda / ℓ) * ε⁻¹ = τ⁻¹ by
      rw [hε, knudsenNumber_apply]; field_simp [hΛ, hℓ, hτ]],
    by rw [hLHS]; exact smul_right_inj (div_ne_zero hΛ hℓ)⟩

/-- Spacetime PDE equivalence between the dimensional relaxation-time BGK PDE, the
Knudsen-rescaled dimensional PDE, and the dimensionless BGK PDE. -/
theorem kinetic_nondimensionalize_pde_iff
    {Fstar : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ}
    {DFstar : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)} {t : ℝ} {x : Fin d → ℝ}
    (hDFstar : HasFDerivAt Fstar DFstar (dimlessTime normLambda ℓ t, dimlessSpace ℓ x)) :
    let F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ :=
      fun tx ↦ Fstar (dimlessTime normLambda ℓ tx.1, dimlessSpace ℓ tx.2)
    let DF := DFstar.comp (nondimLinearMap d normLambda ℓ)
    ((DF (1, 0) + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1) =
        τ⁻¹ • (M (kineticProjector k p *ᵥ F (t, x)) - F (t, x))) ↔
      (DF (1, 0) + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1) =
        (normLambda / ℓ) • (ε⁻¹ • (M (kineticProjector k p *ᵥ F (t, x)) - F (t, x))))) ∧
    ((DF (1, 0) + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1) =
        (normLambda / ℓ) • (ε⁻¹ • (M (kineticProjector k p *ᵥ F (t, x)) - F (t, x)))) ↔
      (DFstar (1, 0) + ∑ i : Fin d,
          kineticVelMatrix p (dimlessVel normLambda (vel i)) *ᵥ DFstar (0, Pi.single i 1) =
        ε⁻¹ • (M (kineticProjector k p *ᵥ Fstar (dimlessTime normLambda ℓ t, dimlessSpace ℓ x)) -
          Fstar (dimlessTime normLambda ℓ t, dimlessSpace ℓ x)))) := by
  intro F DF
  obtain ⟨_, hFt, hFx⟩ := kinetic_nondimensionalize_hasFDerivAt normLambda ℓ hDFstar
  exact kinetic_nondimensionalize_eq_iff hΛ hℓ hτ hε hFt hFx
end NondimEquiv
end Nondimensionalization

/-! ### 2. Jacobian Chain Rules and BGK Chapman--Enskog Expansion -/

section BGKDefs
variable {d k p : ℕ}
/-- Spatial gradient vector `(∂_{x_1} u, ..., ∂_{x_d} u)` in `Fin d × Fin p → ℝ`. -/
def gradVec (u_x : Fin d → Fin p → ℝ) : Fin d × Fin p → ℝ := fun ⟨j, c⟩ ↦ u_x j c
lemma gradVec_def (u_x : Fin d → Fin p → ℝ) : gradVec u_x = fun ⟨j, c⟩ ↦ u_x j c := by rfl
@[simp, grind =] lemma gradVec_apply (u_x : Fin d → Fin p → ℝ) (j : Fin d) (c : Fin p) :
    gradVec u_x (j, c) = u_x j c := by rfl
/-- Assembled convective flux vector `(f_1(u), ..., f_d(u))` in `Fin d × Fin p → ℝ`. -/
def fluxVec (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) : Fin d × Fin p → ℝ :=
  fun ⟨i, r⟩ ↦ flux i u r
lemma fluxVec_def (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) :
    fluxVec flux u = fun ⟨i, r⟩ ↦ flux i u r := by rfl
@[simp, grind =] lemma fluxVec_apply (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) (i : Fin d) (r : Fin p) : fluxVec flux u (i, r) = flux i u r := by rfl
variable (vel : Fin d → Fin k → ℝ) (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ))
  (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
/-- Unscaled BGK diffusion block `ℙ Λ_i Λ_j M'(u) - f'_i(u) f'_j(u)`. -/
noncomputable def bgkDiffTensor (u : Fin p → ℝ) (i j : Fin d) : Matrix (Fin p) (Fin p) ℝ :=
  kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j) *
    maxwellianJacobian M u - fluxJacobian (flux i) u * fluxJacobian (flux j) u
lemma bgkDiffTensor_def (u : Fin p → ℝ) (i j : Fin d) :
    bgkDiffTensor vel flux M u i j =
      kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j) *
        maxwellianJacobian M u - fluxJacobian (flux i) u * fluxJacobian (flux j) u := by rfl
@[simp, grind =] lemma bgkDiffTensor_apply (u : Fin p → ℝ) (i j : Fin d) (r c : Fin p) :
    bgkDiffTensor vel flux M u i j r c =
      (jVelMatrix vel M u - jFluxMatrix flux u) (i, r) (j, c) := by
  simp [bgkDiffTensor_def, jVelMatrix_apply, jFluxMatrix_apply]
/-- Unscaled BGK diffusive flux `∑_j [ℙ Λ_i Λ_j M'(u) - f'_i(u) f'_j(u)] u_{x_j}`. -/
noncomputable def bgkDiffFlux (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ) (i : Fin d) : Fin p → ℝ :=
  ∑ j : Fin d, bgkDiffTensor vel flux M u i j *ᵥ u_x j
lemma bgkDiffFlux_def (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ) (i : Fin d) :
    bgkDiffFlux vel flux M u u_x i = ∑ j : Fin d, bgkDiffTensor vel flux M u i j *ᵥ u_x j := by rfl
@[simp, grind =] lemma bgkDiffFlux_apply (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ)
    (i : Fin d) (r : Fin p) :
    bgkDiffFlux vel flux M u u_x i r =
      (∑ j : Fin d, bgkDiffTensor vel flux M u i j *ᵥ u_x j) r := by rfl
/-- Unscaled collision-matrix diffusive flux `(C̃⁻¹ (J_Λ - J_f) ∇_x u)_i`. -/
noncomputable def collDiffFlux (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ) (i : Fin d) : Fin p → ℝ :=
  fun r ↦ (C_tilde_inv *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) (i, r)
lemma collDiffFlux_def (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ) (i : Fin d) :
    collDiffFlux vel flux M C_tilde_inv u u_x i = fun r ↦
      (C_tilde_inv *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) (i, r) := by rfl
@[simp, grind =] lemma collDiffFlux_apply (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) (u_x : Fin d → Fin p → ℝ) (i : Fin d) (r : Fin p) :
    collDiffFlux vel flux M C_tilde_inv u u_x i r =
      (C_tilde_inv *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) (i, r) := by rfl
/-- Explicit second-order Chapman--Enskog flux remainder coefficient for inverse block
`C_tilde_inv`. -/
noncomputable def chapmanRemainder (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) (G_t : Fin k × Fin p → ℝ) (G_x : Fin d → Fin k × Fin p → ℝ) :
    Fin d × Fin p → ℝ :=
  C_tilde_inv *ᵥ
    (firstOrderBlock p vel *ᵥ (G_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ G_x j) -
      fun ⟨i, r⟩ ↦ (fluxJacobian (flux i) u *ᵥ
        (∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j))) r)
lemma chapmanRemainder_def (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (u : Fin p → ℝ) (G_t : Fin k × Fin p → ℝ) (G_x : Fin d → Fin k × Fin p → ℝ) :
    chapmanRemainder vel flux C_tilde_inv u G_t G_x = C_tilde_inv *ᵥ
      (firstOrderBlock p vel *ᵥ (G_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ G_x j) -
        fun ⟨i, r⟩ ↦ (fluxJacobian (flux i) u *ᵥ
          (∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j))) r) := by rfl
@[simp, grind =] lemma chapmanRemainder_apply
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (u : Fin p → ℝ)
    (G_t : Fin k × Fin p → ℝ) (G_x : Fin d → Fin k × Fin p → ℝ) (ir : Fin d × Fin p) :
    chapmanRemainder vel flux C_tilde_inv u G_t G_x ir = (C_tilde_inv *ᵥ
      (firstOrderBlock p vel *ᵥ (G_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ G_x j) -
        fun ⟨i, r⟩ ↦ (fluxJacobian (flux i) u *ᵥ
          (∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j))) r)) ir := by
  rfl
end BGKDefs

section BGKChapmanEnskog
variable {d k p : ℕ} {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
  {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {normLambda ℓ ε : ℝ}
/-- Matrix multiplication by `fluxJacobian f u` realizes `fderiv ℝ f u`. -/
theorem fluxJacobian_mulVec_eq_fderiv {f : (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ}
    (v : Fin p → ℝ) : fluxJacobian f u *ᵥ v = fderiv ℝ f u v := by
  have hv : v = ∑ c : Fin p, v c • Pi.single c (1 : ℝ) := by ext c; simp [Pi.single_apply]
  ext r; rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv, map_sum]; simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [fluxJacobian_apply, mul_comm]
/-- Matrix multiplication by `maxwellianJacobian M u` realizes `fderiv ℝ M u`. -/
theorem maxwellianJacobian_mulVec_eq_fderiv {u : Fin p → ℝ} (v : Fin p → ℝ) :
    maxwellianJacobian M u *ᵥ v = fderiv ℝ M u v := by
  have hv : v = ∑ c : Fin p, v c • Pi.single c (1 : ℝ) := by ext c; simp [Pi.single_apply]
  ext wr; rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv, map_sum]; simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [maxwellianJacobian_apply, mul_comm]
/-- Differentiable chain rule for `flux i ∘ u`. -/
theorem flux_comp_hasFDerivAt {f : (Fin p → ℝ) → (Fin p → ℝ)}
    {u : ℝ × (Fin d → ℝ) → Fin p → ℝ} {Du : ℝ × (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)}
    {t : ℝ} {x : Fin d → ℝ}
    (hDu : HasFDerivAt u Du (t, x)) (hf : DifferentiableAt ℝ f (u (t, x))) :
    HasFDerivAt (fun tx ↦ f (u tx)) ((fderiv ℝ f (u (t, x))).comp Du) (t, x) ∧
      ((fderiv ℝ f (u (t, x))).comp Du) (1, 0) = fluxJacobian f (u (t, x)) *ᵥ Du (1, 0) ∧
      ∀ j : Fin d, ((fderiv ℝ f (u (t, x))).comp Du) (0, Pi.single j 1) =
        fluxJacobian f (u (t, x)) *ᵥ Du (0, Pi.single j 1) :=
  ⟨hf.hasFDerivAt.comp (t, x) hDu, (fluxJacobian_mulVec_eq_fderiv (Du (1, 0))).symm,
    fun j ↦ (fluxJacobian_mulVec_eq_fderiv (Du (0, Pi.single j 1))).symm⟩
/-- Differentiable chain rule for `M ∘ u`. -/
theorem maxwellian_comp_hasFDerivAt {u : ℝ × (Fin d → ℝ) → Fin p → ℝ}
    {Du : ℝ × (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)} {t : ℝ} {x : Fin d → ℝ}
    (hDu : HasFDerivAt u Du (t, x)) (hM : DifferentiableAt ℝ M (u (t, x))) :
    HasFDerivAt (fun tx ↦ M (u tx)) ((fderiv ℝ M (u (t, x))).comp Du) (t, x) ∧
      ((fderiv ℝ M (u (t, x))).comp Du) (1, 0) = maxwellianJacobian M (u (t, x)) *ᵥ Du (1, 0) ∧
      ∀ j : Fin d, ((fderiv ℝ M (u (t, x))).comp Du) (0, Pi.single j 1) =
        maxwellianJacobian M (u (t, x)) *ᵥ Du (0, Pi.single j 1) :=
  ⟨hM.hasFDerivAt.comp (t, x) hDu, (maxwellianJacobian_mulVec_eq_fderiv (Du (1, 0))).symm,
    fun j ↦ (maxwellianJacobian_mulVec_eq_fderiv (Du (0, Pi.single j 1))).symm⟩
/-- Differentiating `ℙ M(u) = u` and `ℙ Λ_i M(u) = f_i(u)` expresses `ℙ M'(u) v` and
`ℙ Λ_i M'(u) v` in terms of `v` and `f'_i(u) v`. -/
theorem maxwellianJacobian_moments (hM : IsValidMaxwellian vel flux M) {u : Fin p → ℝ}
    (hDiffM : DifferentiableAt ℝ M u) :
    (∀ v : Fin p → ℝ, kineticProjector k p *ᵥ (maxwellianJacobian M u *ᵥ v) = v) ∧
      (∀ i : Fin d, DifferentiableAt ℝ (flux i) u → ∀ v : Fin p → ℝ,
        kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ (maxwellianJacobian M u *ᵥ v)) =
          fluxJacobian (flux i) u *ᵥ v) := by
  obtain ⟨hM0, hM1⟩ := isValidMaxwellian_iff.mp hM
  refine ⟨fun v ↦ ?_, fun i hDiffFi v ↦ ?_⟩
  · let PMap := (kineticProjector k p).toLin'.toContinuousLinearMap
    have hcomp : HasFDerivAt (fun y ↦ y) (PMap.comp (fderiv ℝ M u)) u := by
      convert PMap.hasFDerivAt.comp u hDiffM.hasFDerivAt using 1; funext y; exact (hM0 y).symm
    rw [maxwellianJacobian_mulVec_eq_fderiv v]
    simpa [PMap, Matrix.toLin'_apply'] using DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id u)) v
  · let JMap := (kineticProjector k p * kineticVelMatrix p (vel i)).toLin'.toContinuousLinearMap
    have hcomp : HasFDerivAt (flux i) (JMap.comp (fderiv ℝ M u)) u := by
      convert JMap.hasFDerivAt.comp u hDiffM.hasFDerivAt using 1
      funext y; simpa [JMap, Matrix.toLin'_apply', Matrix.mulVec_mulVec] using (hM1 y i).symm
    rw [maxwellianJacobian_mulVec_eq_fderiv v, fluxJacobian_mulVec_eq_fderiv v]
    simpa [JMap, Matrix.toLin'_apply'] using DFunLike.congr_fun (hcomp.unique hDiffFi.hasFDerivAt) v
/-- Block identity `(f'_i(u) u_t)_r = -(J_f ∇_x u)_{i,r} + (f'_i(u) R_u)_r` when
`u_t + ∑_j f'_j(u) u_{x_j} = R_u`. -/
theorem jFluxMatrix_mulVec_add_remainder {u u_t R_u : Fin p → ℝ} {u_x : Fin d → Fin p → ℝ}
    (hEq : u_t + ∑ j : Fin d, fluxJacobian (flux j) u *ᵥ u_x j = R_u) (i : Fin d) (r : Fin p) :
    (fluxJacobian (flux i) u *ᵥ u_t) r =
      -(jFluxMatrix flux u *ᵥ gradVec u_x) (i, r) + (fluxJacobian (flux i) u *ᵥ R_u) r := by
  rw [eq_sub_of_add_eq hEq, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_sum]
  have hsum : (∑ j : Fin d, fluxJacobian (flux i) u *ᵥ (fluxJacobian (flux j) u *ᵥ u_x j)) r =
      (jFluxMatrix flux u *ᵥ gradVec u_x) (i, r) := by
    rw [Finset.sum_apply]; simp_rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, jFluxMatrix_apply, gradVec_apply, Fintype.sum_prod_type]
  rw [hsum]; ring
/-- Block identity `∑_j (ℙ Λ_i Λ_j) M'(u) u_{x_j} = (J_Λ ∇_x u)_i`. -/
theorem jVelMatrix_mulVec_eq {u : Fin p → ℝ} (u_x : Fin d → Fin p → ℝ) (i : Fin d) (r : Fin p) :
    (∑ j : Fin d,
        (kineticProjector k p * kineticVelMatrix p (vel i) * kineticVelMatrix p (vel j)) *ᵥ
          (maxwellianJacobian M u *ᵥ u_x j)) r =
      (jVelMatrix vel M u *ᵥ gradVec u_x) (i, r) := by
  rw [Finset.sum_apply]; simp_rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, jVelMatrix_apply, gradVec_apply, Fintype.sum_prod_type]
private theorem chapman_inv_iff_aux {α : Type*} [Fintype α] [DecidableEq α]
    {A A_inv : Matrix α α ℝ} (hR : A * A_inv = 1) (hL : A_inv * A = 1)
    {normLambda ℓ ε : ℝ} (hΛ : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0) (lhs eqF F : α → ℝ) :
    lhs = (normLambda / ℓ) • (ε⁻¹ • (A *ᵥ (eqF - F))) ↔
      F = eqF - (ε * ℓ / normLambda) • (A_inv *ᵥ lhs) := by
  have hc : (normLambda / ℓ) * ε⁻¹ ≠ 0 := mul_ne_zero (div_ne_zero hΛ hℓ) (inv_ne_zero hε)
  have hinv : ((normLambda / ℓ) * ε⁻¹)⁻¹ = ε * ℓ / normLambda := by field_simp [hΛ, hℓ, hε]
  rw [smul_smul]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (fun v ↦ ((normLambda / ℓ) * ε⁻¹)⁻¹ • (A_inv *ᵥ v)) h
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ hc, one_smul, hinv] at hm; rw [hm]; abel
  · have hm := congrArg (fun v ↦ ((normLambda / ℓ) * ε⁻¹) • (A *ᵥ v))
      (sub_eq_of_eq_add' (add_eq_of_eq_sub h).symm)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, smul_smul, ← hinv,
      mul_inv_cancel₀ hc, one_smul] at hm; exact hm.symm

section BGKPointwise
variable {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
  {u_t : Fin p → ℝ} {u_x : Fin d → Fin p → ℝ}
  {G_t : Fin k × Fin p → ℝ} {G_x : Fin d → Fin k × Fin p → ℝ}
/-- Macroscopic conservation law obtained by projecting the BGK kinetic equation with `ℙ`. -/
theorem bgk_macroscopic_conservation (hM : IsValidMaxwellian vel flux M) (c : ℝ)
    (hKin : F_t + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ F_x i =
      c • (M (kineticProjector k p *ᵥ F) - F)) :
    kineticProjector k p *ᵥ F_t +
      ∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F_x i) = 0 := by
  have hL := congrArg (kineticProjector k p *ᵥ ·) hKin
  rwa [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_sub,
    (isValidMaxwellian_iff.mp hM).1, sub_self, smul_zero] at hL
/-- Exact algebraic Chapman--Enskog inversion of the BGK kinetic equation. -/
theorem bgk_chapman_inversion_iff (hΛ : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0) :
    F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j =
        (normLambda / ℓ) • (ε⁻¹ • (M (kineticProjector k p *ᵥ F) - F)) ↔
      F = M (kineticProjector k p *ᵥ F) -
        (ε * ℓ / normLambda) • (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j) := by
  simpa only [Matrix.one_mulVec] using
    chapman_inv_iff_aux (A := (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)) (A_inv := 1)
      (Matrix.mul_one 1) (Matrix.one_mul 1) hΛ hℓ hε
      (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j) (M (kineticProjector k p *ᵥ F)) F

section BGKExpansion
variable (hM : IsValidMaxwellian vel flux M)
  (hDiffM : DifferentiableAt ℝ M (kineticProjector k p *ᵥ F))
  (hDiffF : ∀ i : Fin d, DifferentiableAt ℝ (flux i) (kineticProjector k p *ᵥ F))
  (hCons : u_t + ∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ F_x j) = 0)
  (hGt : F_t - maxwellianJacobian M (kineticProjector k p *ᵥ F) *ᵥ u_t =
    -(ε * ℓ / normLambda) • G_t)
  (hGx : ∀ j : Fin d, F_x j - maxwellianJacobian M (kineticProjector k p *ᵥ F) *ᵥ u_x j =
    -(ε * ℓ / normLambda) • G_x j)
include hM hDiffM hDiffF hCons hGt hGx

/-- Unified exact first-order block Chapman--Enskog flux expansion for any inverse collision
block `C_tilde_inv`. -/
theorem firstOrderBlock_expansion_exact (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hFirst : firstOrderBlock p vel *ᵥ F =
      fluxVec flux (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) • (C_tilde_inv *ᵥ
        (firstOrderBlock p vel *ᵥ (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j)))) :
    let u := kineticProjector k p *ᵥ F; let δ := ε * ℓ / normLambda
    firstOrderBlock p vel *ᵥ F = fluxVec flux u -
      δ • (C_tilde_inv *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) +
      (δ ^ 2) • chapmanRemainder vel flux C_tilde_inv u G_t G_x := by
  intro u δ; obtain ⟨_, hM1⟩ := maxwellianJacobian_moments hM hDiffM
  have hFt_d : F_t = maxwellianJacobian M u *ᵥ u_t - δ • G_t := by
    rw [eq_add_of_sub_eq hGt, neg_smul]; abel
  have hFx_d : ∀ j, F_x j = maxwellianJacobian M u *ᵥ u_x j - δ • G_x j := fun j ↦ by
    rw [eq_add_of_sub_eq (hGx j), neg_smul]; abel
  have hRu : u_t + ∑ j : Fin d, fluxJacobian (flux j) u *ᵥ u_x j =
      δ • ∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j) := by
    have hsum : (∑ j, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ F_x j)) =
        (∑ j, fluxJacobian (flux j) u *ᵥ u_x j) -
          δ • ∑ j, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j) := by
      simp_rw [hFx_d, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ hM1 j (hDiffF j) (u_x j)
    rw [hsum] at hCons; exact eq_of_sub_eq_zero (by rw [← hCons]; abel)
  have hBlock : firstOrderBlock p vel *ᵥ (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j) =
      (jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x - δ •
        (firstOrderBlock p vel *ᵥ (G_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ G_x j) -
          fun ⟨i, r⟩ ↦ (fluxJacobian (flux i) u *ᵥ
            (∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x j))) r) := by
    rw [show F_t + ∑ j, kineticVelMatrix p (vel j) *ᵥ F_x j = (maxwellianJacobian M u *ᵥ u_t +
          ∑ j, kineticVelMatrix p (vel j) *ᵥ (maxwellianJacobian M u *ᵥ u_x j)) -
          δ • (G_t + ∑ j, kineticVelMatrix p (vel j) *ᵥ G_x j) by
        simp_rw [hFt_d, hFx_d, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum]; rw [smul_add]; abel,
      Matrix.mulVec_sub, Matrix.mulVec_smul]; ext ⟨i, r⟩
    have hL1 : (firstOrderBlock p vel *ᵥ (maxwellianJacobian M u *ᵥ u_t +
          ∑ j, kineticVelMatrix p (vel j) *ᵥ (maxwellianJacobian M u *ᵥ u_x j))) (i, r) =
        (fluxJacobian (flux i) u *ᵥ u_t) r + (jVelMatrix vel M u *ᵥ gradVec u_x) (i, r) := by
      rw [Matrix.mulVec_add, Pi.add_apply, firstOrderBlock_mulVec, hM1 i (hDiffF i) u_t,
        ← jVelMatrix_mulVec_eq u_x i r, firstOrderBlock_mulVec]
      congr 1; refine congrFun ?_ r; simp_rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hft := jFluxMatrix_mulVec_add_remainder hRu i r; rw [Matrix.mulVec_smul] at hft
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec] at hft ⊢
    rw [hL1, hft]; ring
  rw [hFirst, hBlock, Matrix.mulVec_sub, Matrix.mulVec_smul]
  ext ⟨i, r⟩; simp only [chapmanRemainder_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- Exact pointwise first-order BGK flux expansion with explicit second-order residual. -/
theorem bgk_flux_expansion_exact
    (hInv : F = M (kineticProjector k p *ᵥ F) -
      (ε * ℓ / normLambda) • (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j)) (i : Fin d) :
    let u := kineticProjector k p *ᵥ F; let δ := ε * ℓ / normLambda
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F) =
      flux i u - δ • bgkDiffFlux vel flux M u u_x i +
        (δ ^ 2) • (fun r ↦ chapmanRemainder vel flux 1 u G_t G_x (i, r)) := by
  intro u δ
  have hex := firstOrderBlock_expansion_exact hM hDiffM hDiffF hCons hGt hGx 1 <| by
    ext ⟨i', r⟩; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec,
      firstOrderBlock_mulVec]; nth_rw 1 [hInv]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      (isValidMaxwellian_iff.mp hM).2, fluxVec_apply, firstOrderBlock_mulVec]; rfl
  ext r; have hrow := congrFun hex (i, r)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fluxVec_apply,
    firstOrderBlock_mulVec, Matrix.one_mulVec] at hrow ⊢
  rw [hrow, show bgkDiffFlux vel flux M u u_x i r =
      ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x) (i, r) by
    rw [bgkDiffFlux_apply, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, bgkDiffTensor_apply, Matrix.sub_apply, gradVec_apply,
      Fintype.sum_prod_type]]

end BGKExpansion
end BGKPointwise

/-- Differentiable spacetime field form of BGK macroscopic conservation. -/
theorem bgk_macroscopic_conservation_hasFDerivAt (hM : IsValidMaxwellian vel flux M) (c : ℝ)
    {F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ} {t : ℝ} {x : Fin d → ℝ}
    {DF : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)} (hDF : HasFDerivAt F DF (t, x))
    (hPDE : DF (1, 0) + ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1) =
      c • (M (kineticProjector k p *ᵥ F (t, x)) - F (t, x))) :
    let PMap := (kineticProjector k p).toLin'.toContinuousLinearMap
    let JMap : Fin d → (Fin k × Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fun i ↦
      (kineticProjector k p * kineticVelMatrix p (vel i)).toLin'.toContinuousLinearMap
    HasFDerivAt (fun tx ↦ kineticProjector k p *ᵥ F tx) (PMap.comp DF) (t, x) ∧
      (∀ i : Fin d, HasFDerivAt
        (fun tx ↦ kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F tx))
        ((JMap i).comp DF) (t, x)) ∧
      (PMap.comp DF) (1, 0) + ∑ i : Fin d, ((JMap i).comp DF) (0, Pi.single i 1) = 0 := by
  intro PMap JMap; refine ⟨?_, fun i ↦ ?_, ?_⟩
  · convert PMap.hasFDerivAt.comp (t, x) hDF using 1; ext tx; simp [PMap, Matrix.toLin'_apply']
  · convert (JMap i).hasFDerivAt.comp (t, x) hDF using 1; ext tx; simp [JMap, Matrix.toLin'_apply']
  · simpa [PMap, JMap, Matrix.mulVec_mulVec] using bgk_macroscopic_conservation hM c hPDE

/-- Spacetime `HasFDerivAt` extraction feeding `bgk_flux_expansion_exact` when the BGK PDE
holds on a neighborhood of `(t, x)`. -/
theorem bgk_flux_expansion_pde_exact (hM : IsValidMaxwellian vel flux M)
    {F K : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ}
    {DF DK : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)} {t : ℝ} {x : Fin d → ℝ}
    (hDF : HasFDerivAt F DF (t, x)) (hDK : HasFDerivAt K DK (t, x))
    (hK_at : K (t, x) =
      DF (1, 0) + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ DF (0, Pi.single j 1))
    (hCons : kineticProjector k p *ᵥ K (t, x) = 0)
    (hPDE_nhds : ∀ᶠ tx in 𝓝 (t, x),
      F tx - M (kineticProjector k p *ᵥ F tx) = -(ε * ℓ / normLambda) • K tx)
    (hDiffM : DifferentiableAt ℝ M (kineticProjector k p *ᵥ F (t, x)))
    (hDiffF : ∀ i : Fin d, DifferentiableAt ℝ (flux i) (kineticProjector k p *ᵥ F (t, x)))
    (i : Fin d) :
    let u := kineticProjector k p *ᵥ F (t, x)
    let u_x : Fin d → Fin p → ℝ := fun j ↦ kineticProjector k p *ᵥ DF (0, Pi.single j 1)
    let δ := ε * ℓ / normLambda
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F (t, x)) =
      flux i u - δ • bgkDiffFlux vel flux M u u_x i +
        (δ ^ 2) • (fun r ↦ chapmanRemainder vel flux 1 u (DK (1, 0))
          (fun j ↦ DK (0, Pi.single j 1)) (i, r)) := by
  intro u u_x δ
  let PMap := (kineticProjector k p).toLin'.toContinuousLinearMap
  have hDu : HasFDerivAt (fun tx ↦ kineticProjector k p *ᵥ F tx) (PMap.comp DF) (t, x) := by
    convert PMap.hasFDerivAt.comp (t, x) hDF using 1; ext tx; simp [PMap, Matrix.toLin'_apply']
  have hDerivEq := ((hDF.fun_sub (hDiffM.hasFDerivAt.comp (t, x) hDu)).congr_of_eventuallyEq
      (EventuallyEq.symm hPDE_nhds)).unique (hDK.fun_const_smul (-(ε * ℓ / normLambda)))
  refine bgk_flux_expansion_exact hM hDiffM hDiffF
    (by rw [← Matrix.mulVec_sum, ← Matrix.mulVec_add, ← hK_at]; exact hCons)
    (by rw [maxwellianJacobian_mulVec_eq_fderiv]
        simpa [PMap, Matrix.toLin'_apply'] using DFunLike.congr_fun hDerivEq (1, 0))
    (fun j ↦ by rw [maxwellianJacobian_mulVec_eq_fderiv]
                simpa [PMap, Matrix.toLin'_apply', u_x] using
                  DFunLike.congr_fun hDerivEq (0, Pi.single j 1))
    (by have hAt : F (t, x) - M u = -(δ • K (t, x)) := by
          simpa [u, δ, neg_smul] using hPDE_nhds.self_of_nhds
        rw [← hK_at, sub_eq_add_neg, ← hAt]; abel) i

private theorem isBigO_scaled_sq (ℓ normLambda : ℝ) :
    (fun ε : ℝ ↦ (ε * ℓ / normLambda) ^ 2) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  rw [show (fun ε : ℝ ↦ (ε * ℓ / normLambda) ^ 2) = ((ℓ / normLambda) ^ 2) • (fun ε ↦ ε ^ 2) by
    ext ε; simp; ring]; exact (isBigO_refl _ _).const_smul_left _
private theorem isBigO_univ_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {f : ι → ℝ → E} {l : Filter ℝ} (hf : ∀ i : ι, f i =O[l] (1 : ℝ → ℝ)) :
    (fun ε ↦ ∑ i : ι, f i ε) =O[l] (1 : ℝ → ℝ) := by
  convert IsBigO.sum fun i (_ : i ∈ Finset.univ) ↦ hf i using 1; ext ε; simp
private theorem isBigO_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) {v : ℝ → β → ℝ} {l : Filter ℝ} (hv : v =O[l] (1 : ℝ → ℝ)) :
    (fun ε ↦ A *ᵥ v ε) =O[l] (1 : ℝ → ℝ) := by
  classical
  let L := A.toLin'.toContinuousLinearMap
  simpa [L, Matrix.toLin'_apply'] using (L.isBigO_comp _ _).trans hv
private theorem isBigO_clm_apply {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → (E →L[ℝ] F)} {v : ℝ → E} {l : Filter ℝ}
    (hL : L =O[l] (1 : ℝ → ℝ)) (hv : v =O[l] (1 : ℝ → ℝ)) :
    (fun ε ↦ L ε (v ε)) =O[l] (1 : ℝ → ℝ) := by
  rw [Asymptotics.isBigO_iff] at hL hv ⊢; obtain ⟨c₁, hc₁⟩ := hL; obtain ⟨c₂, hc₂⟩ := hv
  refine ⟨max c₁ 0 * max c₂ 0, ?_⟩
  filter_upwards [hc₁, hc₂] with ε h1 h2
  calc ‖L ε (v ε)‖ ≤ ‖L ε‖ * ‖v ε‖ := ContinuousLinearMap.le_opNorm (L ε) (v ε)
    _ ≤ max c₁ 0 * max c₂ 0 * ‖(1 : ℝ → ℝ) ε‖ := by
      simpa using mul_le_mul (by simpa using h1.trans (mul_le_mul_of_nonneg_right (le_max_left c₁ 0)
        (by simp))) (by simpa using h2.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ 0)
        (by simp))) (norm_nonneg _) (le_max_right c₁ 0)

section SpacetimeDivergence
variable {F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ}
  {DF : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)}
  {S : Fin d → (Fin d → ℝ) → Fin p → ℝ} {t : ℝ} {x : Fin d → ℝ}
  (hDF : HasFDerivAt F DF (t, x))
  (hCons : kineticProjector k p *ᵥ DF (1, 0) + ∑ i : Fin d,
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1)) = 0)
  (hDiffF : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ flux i (kineticProjector k p *ᵥ F (t, z))) x)
  (hDiffS : ∀ i : Fin d, DifferentiableAt ℝ (S i) x)
include hDF hCons hDiffF hDiffS

private theorem divergence_chapmanEnskog_exact (diffFlux : Fin d → (Fin d → ℝ) → Fin p → ℝ)
    (hFluxExp : ∀ᶠ y in 𝓝 x, ∀ i : Fin d,
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F (t, y)) =
        flux i (kineticProjector k p *ᵥ F (t, y)) - (ε * ℓ / normLambda) • diffFlux i y +
          ((ε * ℓ / normLambda) ^ 2) • S i y)
    (hDiffD : ∀ i : Fin d, DifferentiableAt ℝ (diffFlux i) x) :
    kineticProjector k p *ᵥ DF (1, 0) + ∑ i : Fin d,
        fderiv ℝ (fun z ↦ flux i (kineticProjector k p *ᵥ F (t, z))) x (Pi.single i 1) =
      (ε * ℓ / normLambda) • (∑ i : Fin d, fderiv ℝ (diffFlux i) x (Pi.single i 1)) -
        ((ε * ℓ / normLambda) ^ 2) • (∑ i : Fin d, fderiv ℝ (S i) x (Pi.single i 1)) := by
  let JMap : Fin d → (Fin k × Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fun i ↦
    (kineticProjector k p * kineticVelMatrix p (vel i)).toLin'.toContinuousLinearMap
  have hFx_sp : HasFDerivAt (fun z ↦ F (t, z))
      (DF.comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) x :=
    hDF.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hDiv_i : ∀ i : Fin d,
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ DF (0, Pi.single i 1)) =
        fderiv ℝ (fun z ↦ flux i (kineticProjector k p *ᵥ F (t, z))) x (Pi.single i 1) -
          (ε * ℓ / normLambda) • fderiv ℝ (diffFlux i) x (Pi.single i 1) +
          ((ε * ℓ / normLambda) ^ 2) • fderiv ℝ (S i) x (Pi.single i 1) := fun i ↦ by
    have hProj : HasFDerivAt
        (fun z ↦ kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F (t, z)))
        ((JMap i).comp (DF.comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))) x := by
      convert (JMap i).hasFDerivAt.comp x hFx_sp using 1; ext z; simp [JMap, Matrix.toLin'_apply']
    have hEqD := hProj.unique ((((hDiffF i).hasFDerivAt.fun_sub
        ((hDiffD i).hasFDerivAt.fun_const_smul (ε * ℓ / normLambda))).fun_add
        ((hDiffS i).hasFDerivAt.fun_const_smul ((ε * ℓ / normLambda) ^ 2))).congr_of_eventuallyEq
      (hFluxExp.mono fun z hz ↦ hz i))
    simpa [JMap, Matrix.toLin'_apply', Matrix.mulVec_mulVec] using
      DFunLike.congr_fun hEqD (Pi.single i 1)
  simp_rw [hDiv_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum] at hCons
  exact eq_of_sub_eq_zero (by rw [← hCons]; abel)

/-- Exact macroscopic BGK Chapman--Enskog PDE with explicit second-order divergence residual. -/
theorem bgk_chapmanEnskog_exact
    (hFluxExp : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, let u := fun z ↦ kineticProjector k p *ᵥ F (t, z)
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F (t, y)) = flux i (u y) -
        (ε * ℓ / normLambda) • bgkDiffFlux vel flux M (u y)
          (fun j ↦ fderiv ℝ u y (Pi.single j 1)) i + ((ε * ℓ / normLambda) ^ 2) • S i y)
    (hDiffD : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ bgkDiffFlux vel flux M
      (kineticProjector k p *ᵥ F (t, z))
      (fun j ↦ fderiv ℝ (fun w ↦ kineticProjector k p *ᵥ F (t, w)) z (Pi.single j 1)) i) x) :
    let u := fun z ↦ kineticProjector k p *ᵥ F (t, z)
    kineticProjector k p *ᵥ DF (1, 0) +
        ∑ i : Fin d, fderiv ℝ (fun z ↦ flux i (u z)) x (Pi.single i 1) =
      (ε * ℓ / normLambda) • (∑ i : Fin d, fderiv ℝ (fun z ↦ bgkDiffFlux vel flux M (u z)
          (fun j ↦ fderiv ℝ u z (Pi.single j 1)) i) x (Pi.single i 1)) -
        ((ε * ℓ / normLambda) ^ 2) • (∑ i : Fin d, fderiv ℝ (S i) x (Pi.single i 1)) :=
  divergence_chapmanEnskog_exact hDF hCons hDiffF hDiffS _ hFluxExp hDiffD

/-- Exact macroscopic collision-matrix Chapman--Enskog PDE with explicit second-order residual. -/
theorem collisionMatrix_chapmanEnskog_exact (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hFluxExp : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, let u := fun z ↦ kineticProjector k p *ᵥ F (t, z)
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F (t, y)) = flux i (u y) -
        (ε * ℓ / normLambda) • collDiffFlux vel flux M C_tilde_inv (u y)
          (fun j ↦ fderiv ℝ u y (Pi.single j 1)) i + ((ε * ℓ / normLambda) ^ 2) • S i y)
    (hDiffD : ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ collDiffFlux vel flux M C_tilde_inv
      (kineticProjector k p *ᵥ F (t, z))
      (fun j ↦ fderiv ℝ (fun w ↦ kineticProjector k p *ᵥ F (t, w)) z (Pi.single j 1)) i) x) :
    let u := fun z ↦ kineticProjector k p *ᵥ F (t, z)
    kineticProjector k p *ᵥ DF (1, 0) +
        ∑ i : Fin d, fderiv ℝ (fun z ↦ flux i (u z)) x (Pi.single i 1) =
      (ε * ℓ / normLambda) • (∑ i : Fin d, fderiv ℝ (fun z ↦ collDiffFlux vel flux M C_tilde_inv
          (u z) (fun j ↦ fderiv ℝ u z (Pi.single j 1)) i) x (Pi.single i 1)) -
        ((ε * ℓ / normLambda) ^ 2) • (∑ i : Fin d, fderiv ℝ (S i) x (Pi.single i 1)) :=
  divergence_chapmanEnskog_exact hDF hCons hDiffF hDiffS _ hFluxExp hDiffD
end SpacetimeDivergence

section SpacetimeBigO
variable {F : ℝ → ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ}
  {DF : ℝ → ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)}
  {S : ℝ → Fin d → (Fin d → ℝ) → Fin p → ℝ} {t : ℝ} {x : Fin d → ℝ}
  (hDF : ∀ᶠ ε in 𝓝 (0 : ℝ), HasFDerivAt (F ε) (DF ε) (t, x))
  (hCons : ∀ᶠ ε in 𝓝 (0 : ℝ), kineticProjector k p *ᵥ DF ε (1, 0) + ∑ i : Fin d,
    kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ DF ε (0, Pi.single i 1)) = 0)
  (hDiffF : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d,
    DifferentiableAt ℝ (fun z ↦ flux i (kineticProjector k p *ᵥ F ε (t, z))) x)
  (hDiffS : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d, DifferentiableAt ℝ (S ε i) x)
  (hS_bd : ∀ i : Fin d, (fun ε ↦ fderiv ℝ (S ε i) x (Pi.single i 1)) =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ))
include hDF hCons hDiffF hDiffS hS_bd

private theorem divergence_chapmanEnskog_isBigO (diffFlux : ℝ → Fin d → (Fin d → ℝ) → Fin p → ℝ)
    (hFluxExp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ i : Fin d,
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F ε (t, y)) =
        flux i (kineticProjector k p *ᵥ F ε (t, y)) - (ε * ℓ / normLambda) • diffFlux ε i y +
          ((ε * ℓ / normLambda) ^ 2) • S ε i y)
    (hDiffD : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d, DifferentiableAt ℝ (diffFlux ε i) x) :
    (fun ε : ℝ ↦ kineticProjector k p *ᵥ DF ε (1, 0) + ∑ i : Fin d,
        fderiv ℝ (fun z ↦ flux i (kineticProjector k p *ᵥ F ε (t, z))) x (Pi.single i 1) -
      (ε * ℓ / normLambda) • ∑ i : Fin d, fderiv ℝ (diffFlux ε i) x (Pi.single i 1))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  refine (show (fun ε : ℝ ↦ (-((ε * ℓ / normLambda) ^ 2)) •
      ∑ i : Fin d, fderiv ℝ (S ε i) x (Pi.single i 1)) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) by
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using
      (isBigO_scaled_sq ℓ normLambda).neg_left.smul (isBigO_univ_sum hS_bd)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hDF, hCons, hFluxExp, hDiffF, hDiffD, hDiffS] with ε h1 h2 h3 h4 h5 h6
  rw [divergence_chapmanEnskog_exact h1 h2 h4 h6 (diffFlux ε) h3 h5]; ext r; simp

/-- Asymptotic `Asymptotics.IsBigO` macroscopic BGK Chapman--Enskog PDE as `ε → 0`. -/
theorem bgk_chapmanEnskog_isBigO
    (hFluxExp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ i : Fin d,
      let u := fun z ↦ kineticProjector k p *ᵥ F ε (t, z)
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F ε (t, y)) = flux i (u y) -
        (ε * ℓ / normLambda) • bgkDiffFlux vel flux M (u y)
          (fun j ↦ fderiv ℝ u y (Pi.single j 1)) i + ((ε * ℓ / normLambda) ^ 2) • S ε i y)
    (hDiffD : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ bgkDiffFlux vel flux M
      (kineticProjector k p *ᵥ F ε (t, z))
      (fun j ↦ fderiv ℝ (fun w ↦ kineticProjector k p *ᵥ F ε (t, w)) z (Pi.single j 1)) i) x) :
    (fun ε : ℝ ↦ let u := fun z ↦ kineticProjector k p *ᵥ F ε (t, z)
      kineticProjector k p *ᵥ DF ε (1, 0) +
          ∑ i : Fin d, fderiv ℝ (fun z ↦ flux i (u z)) x (Pi.single i 1) -
        (ε * ℓ / normLambda) • ∑ i : Fin d, fderiv ℝ (fun z ↦ bgkDiffFlux vel flux M (u z)
          (fun j ↦ fderiv ℝ u z (Pi.single j 1)) i) x (Pi.single i 1))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
  divergence_chapmanEnskog_isBigO hDF hCons hDiffF hDiffS hS_bd _ hFluxExp hDiffD

/-- Asymptotic `Asymptotics.IsBigO` collision-matrix Chapman--Enskog PDE as `ε → 0`. -/
theorem collisionMatrix_chapmanEnskog_isBigO
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hFluxExp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ i : Fin d,
      let u := fun z ↦ kineticProjector k p *ᵥ F ε (t, z)
      kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F ε (t, y)) = flux i (u y) -
        (ε * ℓ / normLambda) • collDiffFlux vel flux M C_tilde_inv (u y)
          (fun j ↦ fderiv ℝ u y (Pi.single j 1)) i + ((ε * ℓ / normLambda) ^ 2) • S ε i y)
    (hDiffD : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ collDiffFlux vel flux M
      C_tilde_inv (kineticProjector k p *ᵥ F ε (t, z))
      (fun j ↦ fderiv ℝ (fun w ↦ kineticProjector k p *ᵥ F ε (t, w)) z (Pi.single j 1)) i) x) :
    (fun ε : ℝ ↦ let u := fun z ↦ kineticProjector k p *ᵥ F ε (t, z)
      kineticProjector k p *ᵥ DF ε (1, 0) +
          ∑ i : Fin d, fderiv ℝ (fun z ↦ flux i (u z)) x (Pi.single i 1) -
        (ε * ℓ / normLambda) • ∑ i : Fin d, fderiv ℝ (fun z ↦ collDiffFlux vel flux M C_tilde_inv
          (u z) (fun j ↦ fderiv ℝ u z (Pi.single j 1)) i) x (Pi.single i 1))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
  divergence_chapmanEnskog_isBigO hDF hCons hDiffF hDiffS hS_bd _ hFluxExp hDiffD
end SpacetimeBigO

/-- Asymptotic `Asymptotics.IsBigO` first-order BGK flux expansion as `ε → 0`. -/
theorem bgk_flux_expansion_isBigO (hM : IsValidMaxwellian vel flux M)
    {F F_t : ℝ → Fin k × Fin p → ℝ} {F_x : ℝ → Fin d → Fin k × Fin p → ℝ}
    {u_t : ℝ → Fin p → ℝ} {u_x : ℝ → Fin d → Fin p → ℝ}
    {G_t : ℝ → Fin k × Fin p → ℝ} {G_x : ℝ → Fin d → Fin k × Fin p → ℝ}
    (hDiffM : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ M (kineticProjector k p *ᵥ F ε))
    (hDiffF : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ i : Fin d, DifferentiableAt ℝ (flux i) (kineticProjector k p *ᵥ F ε))
    (hCons : ∀ᶠ ε in 𝓝 (0 : ℝ),
      u_t ε + ∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ F_x ε j) = 0)
    (hInv : ∀ᶠ ε in 𝓝 (0 : ℝ), F ε = M (kineticProjector k p *ᵥ F ε) -
      (ε * ℓ / normLambda) • (F_t ε + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x ε j))
    (hGt : ∀ᶠ ε in 𝓝 (0 : ℝ), F_t ε - maxwellianJacobian M (kineticProjector k p *ᵥ F ε) *ᵥ u_t ε =
      -(ε * ℓ / normLambda) • G_t ε)
    (hGx : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j : Fin d,
      F_x ε j - maxwellianJacobian M (kineticProjector k p *ᵥ F ε) *ᵥ u_x ε j =
        -(ε * ℓ / normLambda) • G_x ε j)
    (hGt_bd : G_t =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ))
    (hGx_bd : ∀ j : Fin d, (fun ε ↦ G_x ε j) =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ)) (i : Fin d)
    (hDf_bd : (fun ε ↦ fderiv ℝ (flux i) (kineticProjector k p *ᵥ F ε)) =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ)) :
    (fun ε : ℝ ↦ kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ F ε) -
      (flux i (kineticProjector k p *ᵥ F ε) - (ε * ℓ / normLambda) •
        bgkDiffFlux vel flux M (kineticProjector k p *ᵥ F ε) (u_x ε) i))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hS_lin := isBigO_mulVec (kineticProjector k p) <|
    isBigO_mulVec (kineticVelMatrix p (vel i)) <|
      hGt_bd.add (isBigO_univ_sum fun j ↦ isBigO_mulVec (kineticVelMatrix p (vel j)) (hGx_bd j))
  have hS_flux : (fun ε ↦ fluxJacobian (flux i) (kineticProjector k p *ᵥ F ε) *ᵥ
      (∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ G_x ε j)))
      =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ) := by
    simpa only [fluxJacobian_mulVec_eq_fderiv] using isBigO_clm_apply hDf_bd <|
      isBigO_univ_sum fun j ↦ isBigO_mulVec _ (isBigO_mulVec _ (hGx_bd j))
  have hrem : (fun ε ↦ (fun r ↦ chapmanRemainder vel flux 1 (kineticProjector k p *ᵥ F ε)
      (G_t ε) (G_x ε) (i, r))) =O[𝓝 (0 : ℝ)] (1 : ℝ → ℝ) := by
    convert hS_lin.sub hS_flux using 1; ext ε r
    simp [chapmanRemainder_apply, Matrix.one_mulVec, firstOrderBlock_mulVec]
  refine (show (fun ε : ℝ ↦ ((ε * ℓ / normLambda) ^ 2) • (fun r ↦ chapmanRemainder vel flux 1
      (kineticProjector k p *ᵥ F ε) (G_t ε) (G_x ε) (i, r))) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) by
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using
      (isBigO_scaled_sq ℓ normLambda).smul hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [hDiffM, hDiffF, hCons, hInv, hGt, hGx] with ε h1 h2 h3 h4 h5 h6
  exact (sub_eq_of_eq_add' (bgk_flux_expansion_exact hM h1 h2 h3 h5 h6 h4 i)).symm
end BGKChapmanEnskog

/-! ### 3. Collision-Matrix Chapman--Enskog, Bouchut Symmetrizability, and Calibration -/

section CollisionMatrixCE
variable {d h k p : ℕ} {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
  {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
  {normLambda ℓ ε : ℝ}

/-- Invertibility `IsUnit Ω` for the block-diagonal collision matrix in moment space. -/
theorem isUnit_collisionMatrix (hk : 1 + d + h = k)
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) {α : ℝ} (hα : α ≠ 0)
    {C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ} (hC : IsUnit C_tilde) :
    IsUnit (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α C_tilde)) :=
  ⟨⟨_, _, collisionMatrix_mul_inv hk hQ hα hC, inv_mul_collisionMatrix hk hQ hα hC⟩, rfl⟩
private lemma firstOrderBlock_mulVec_maxwellian
    (hM : IsValidMaxwellian vel flux M) (u : Fin p → ℝ) :
    firstOrderBlock p vel *ᵥ M u = fluxVec flux u := by
  ext ⟨i, r⟩; rw [firstOrderBlock_mulVec, (isValidMaxwellian_iff.mp hM).2, fluxVec_apply]

section CollisionPointwise
variable (hk : 1 + d + h = k) (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
  {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
  {u_t : Fin p → ℝ} {u_x : Fin d → Fin p → ℝ}
  {G_t : Fin k × Fin p → ℝ} {G_x : Fin d → Fin k × Fin p → ℝ}
include hQ

/-- Exact algebraic Chapman--Enskog inversion for an invertible collision matrix `Ω`. -/
theorem collisionMatrix_chapman_inversion_iff {α : ℝ} (hα : α ≠ 0)
    {C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ} (hC : IsUnit C_tilde)
    (hΛ : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0) :
    let Q := momentsMatrix vel H
    let Ω := collisionMatrix hk Q (momentCollisionBlock d h p α C_tilde)
    let Ω_inv := collisionMatrix hk Q (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹)
    (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j =
        (normLambda / ℓ) • (ε⁻¹ • (Ω *ᵥ (M (kineticProjector k p *ᵥ F) - F)))) ↔
      (F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
        (Ω_inv *ᵥ (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :=
  chapman_inv_iff_aux (collisionMatrix_mul_inv hk hQ hα hC) (inv_mul_collisionMatrix hk hQ hα hC)
    hΛ hℓ hε _ _ _

/-- First-order moment block equation extracted from invertible `Ω⁻¹`. -/
theorem firstOrderBlock_chapman_eq (hM : IsValidMaxwellian vel flux M) (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hInv : F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
      (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) *ᵥ
        (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :
    firstOrderBlock p vel *ᵥ F = fluxVec flux (kineticProjector k p *ᵥ F) -
      (ε * ℓ / normLambda) • (C_tilde⁻¹ *ᵥ
        (firstOrderBlock p vel *ᵥ (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) := by
  nth_rw 1 [hInv]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    firstOrderBlock_mulVec_maxwellian hM, firstOrderBlock_mul_collisionInv hk hQ α C_tilde,
    Matrix.mulVec_mulVec]

/-- First-order moment block equation extracted from regularized `regCollisionInv`. -/
theorem firstOrderBlock_regChapman_eq (hM : IsValidMaxwellian vel flux M)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hInv : F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
      (regCollisionInv hk (momentsMatrix vel H) C_tilde_inv *ᵥ
        (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :
    firstOrderBlock p vel *ᵥ F = fluxVec flux (kineticProjector k p *ᵥ F) -
      (ε * ℓ / normLambda) • (C_tilde_inv *ᵥ
        (firstOrderBlock p vel *ᵥ (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) := by
  nth_rw 1 [hInv]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    firstOrderBlock_mulVec_maxwellian hM, firstOrderBlock_mul_regCollisionInv hk hQ C_tilde_inv,
    Matrix.mulVec_mulVec]

section CollisionExpansion
variable (hM : IsValidMaxwellian vel flux M)
  (hDiffM : DifferentiableAt ℝ M (kineticProjector k p *ᵥ F))
  (hDiffF : ∀ i : Fin d, DifferentiableAt ℝ (flux i) (kineticProjector k p *ᵥ F))
  (hCons : u_t + ∑ j : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel j) *ᵥ F_x j) = 0)
  (hGt : F_t - maxwellianJacobian M (kineticProjector k p *ᵥ F) *ᵥ u_t =
    -(ε * ℓ / normLambda) • G_t)
  (hGx : ∀ j : Fin d, F_x j - maxwellianJacobian M (kineticProjector k p *ᵥ F) *ᵥ u_x j =
    -(ε * ℓ / normLambda) • G_x j)
include hM hDiffM hDiffF hCons hGt hGx

/-- Exact collision-matrix Chapman--Enskog flux expansion for invertible `Ω`. -/
theorem collisionMatrix_flux_expansion_exact (α : ℝ)
    (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hInv : F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
      (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) *ᵥ
        (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :
    let u := kineticProjector k p *ᵥ F; let δ := ε * ℓ / normLambda
    firstOrderBlock p vel *ᵥ F = fluxVec flux u -
      δ • (C_tilde⁻¹ *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) +
      (δ ^ 2) • chapmanRemainder vel flux C_tilde⁻¹ u G_t G_x :=
  firstOrderBlock_expansion_exact hM hDiffM hDiffF hCons hGt hGx C_tilde⁻¹
    (firstOrderBlock_chapman_eq hk hQ hM α C_tilde hInv)

/-- Exact regularized collision-matrix Chapman--Enskog flux expansion. -/
theorem regCollisionInv_flux_expansion_exact
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hInv : F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
      (regCollisionInv hk (momentsMatrix vel H) C_tilde_inv *ᵥ
        (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :
    let u := kineticProjector k p *ᵥ F; let δ := ε * ℓ / normLambda
    firstOrderBlock p vel *ᵥ F = fluxVec flux u -
      δ • (C_tilde_inv *ᵥ ((jVelMatrix vel M u - jFluxMatrix flux u) *ᵥ gradVec u_x)) +
      (δ ^ 2) • chapmanRemainder vel flux C_tilde_inv u G_t G_x :=
  firstOrderBlock_expansion_exact hM hDiffM hDiffF hCons hGt hGx C_tilde_inv
    (firstOrderBlock_regChapman_eq hk hQ hM C_tilde_inv hInv)
end CollisionExpansion
end CollisionPointwise

/-- Calibration equivalence `(ε ℓ / ‖Λ‖) (C̃⁻¹ (J_Λ - J_f)) = D ↔
(ε ℓ / ‖Λ‖) C̃⁻¹ = D (J_Λ - J_f)⁻¹` when `J_Λ - J_f` is invertible. -/
theorem collisionCalibration_iff {u : Fin p → ℝ}
    (C_tilde_inv D : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (ε ℓ normLambda : ℝ)
    (hJ : IsUnit (jVelMatrix vel M u - jFluxMatrix flux u)) :
    (ε * ℓ / normLambda) • (C_tilde_inv * (jVelMatrix vel M u - jFluxMatrix flux u)) = D ↔
      (ε * ℓ / normLambda) • C_tilde_inv = D * (jVelMatrix vel M u - jFluxMatrix flux u)⁻¹ := by
  let J := jVelMatrix vel M u - jFluxMatrix flux u
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ; rw [← Matrix.smul_mul]
  exact ⟨fun h ↦ by rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJdet, Matrix.mul_one],
    fun h ↦ by rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJdet, Matrix.mul_one]⟩

/-- Scaled calibration equivalence solving explicitly for the inverse collision block `C̃⁻¹`. -/
theorem collisionInv_calibration_iff {u : Fin p → ℝ}
    (C_tilde_inv D : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hε : ε ≠ 0) (hℓ : ℓ ≠ 0) (hΛ : normLambda ≠ 0)
    (hJ : IsUnit (jVelMatrix vel M u - jFluxMatrix flux u)) :
    (ε * ℓ / normLambda) • (C_tilde_inv * (jVelMatrix vel M u - jFluxMatrix flux u)) = D ↔
      C_tilde_inv = (normLambda / (ε * ℓ)) • (D * (jVelMatrix vel M u - jFluxMatrix flux u)⁻¹) := by
  rw [collisionCalibration_iff C_tilde_inv D ε ℓ normLambda hJ]
  have h1 : (normLambda / (ε * ℓ)) * (ε * ℓ / normLambda) = 1 := by field_simp [hε, hℓ, hΛ]
  exact ⟨fun h ↦ by have hs := congrArg ((normLambda / (ε * ℓ)) • ·) h
                    rwa [smul_smul, h1, one_smul] at hs,
    fun h ↦ by have hs := congrArg ((ε * ℓ / normLambda) • ·) h
               rwa [smul_smul, mul_comm (ε * ℓ / normLambda), h1, one_smul] at hs⟩
end CollisionMatrixCE

/-! #### Bouchut Symmetrizability and Invertibility of `J_Λ - J_f` -/

section Bouchut

/-- `l`-th wave `p × p` Maxwellian Jacobian block `M'_l(u)`. -/
noncomputable def maxwellianBlock {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) (l : Fin k) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦ maxwellianJacobian M u (l, r) c
lemma maxwellianBlock_def {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) (l : Fin k) :
    maxwellianBlock M u l = Matrix.of fun r c ↦ maxwellianJacobian M u (l, r) c := by rfl
@[simp, grind =] lemma maxwellianBlock_apply {k p : ℕ} (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (u : Fin p → ℝ) (l : Fin k) (r c : Fin p) :
    maxwellianBlock M u l r c = maxwellianJacobian M u (l, r) c := by rfl

variable {d k p : ℕ} {vel : Fin d → Fin k → ℝ} {flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)}
  {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {u : Fin p → ℝ} {A₀ : Matrix (Fin p) (Fin p) ℝ}

/-- Differentiating `ℙ M(u) = u` yields `∑_l M'_l(u) = I_p`. -/
theorem sum_maxwellianBlock_eq_one (hM : IsValidMaxwellian vel flux M)
    (hDiffM : DifferentiableAt ℝ M u) : ∑ l : Fin k, maxwellianBlock M u l = 1 := by
  obtain ⟨hM0, _⟩ := maxwellianJacobian_moments hM hDiffM; ext r c
  have hv := congrFun (hM0 (Pi.single c 1)) r; rw [kineticProjector_mulVec] at hv
  simpa [Matrix.mulVec_single_one, maxwellianBlock_apply, Matrix.sum_apply, Matrix.one_apply,
    Pi.single_apply, eq_comm] using hv

/-- Differentiating `ℙ Λ_i M(u) = f_i(u)` yields `∑_l vel_i(l) M'_l(u) = f'_i(u)`. -/
theorem sum_vel_smul_maxwellianBlock_eq_fluxJacobian (hM : IsValidMaxwellian vel flux M)
    (hDiffM : DifferentiableAt ℝ M u) (i : Fin d) (hDiffFi : DifferentiableAt ℝ (flux i) u) :
    ∑ l : Fin k, vel i l • maxwellianBlock M u l = fluxJacobian (flux i) u := by
  obtain ⟨_, hM1⟩ := maxwellianJacobian_moments hM hDiffM; ext r c
  have hv := congrFun (hM1 i hDiffFi (Pi.single c 1)) r; rw [kineticProjector_mulVec] at hv
  simpa [kineticVelMatrix_mulVec, Matrix.mulVec_single_one, maxwellianBlock_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hv

private theorem kineticProjector_mul_kineticVelMatrix_apply (v : Fin k → ℝ)
    (r : Fin p) (l : Fin k) (c : Fin p) :
    (kineticProjector k p * kineticVelMatrix p v) r (l, c) = if r = c then v l else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single c]
    · simp only [kineticProjector_apply, kineticVelMatrix_apply]; split_ifs <;> simp_all
    · intro _ _ hs; simp [kineticVelMatrix_apply, hs]
    · simp
  · intro _ _ hw; simp [kineticVelMatrix_apply, hw]
  · simp
private theorem one_kronecker_mul_entry (A₀ : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (i j : Fin d) (r c : Fin p) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * B) (i, r) (j, c) =
      ∑ s : Fin p, A₀ r s * B (i, s) (j, c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ ↦ by simp
  · intro _ _ hi'; simp [hi'.symm]
  · simp
private theorem jVelMatrix_entry_eq (vel : Fin d → Fin k → ℝ)
    (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ) (i j : Fin d) (s c : Fin p) :
    jVelMatrix vel M u (i, s) (j, c) =
      ∑ l : Fin k, (vel i l * vel j l) * maxwellianBlock M u l s c := by
  rw [jVelMatrix_apply, Matrix.mul_apply, Matrix.mul_assoc, kineticVelMatrix_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_eq_single s]
  · simp [kineticProjector_mul_kineticVelMatrix_apply, maxwellianBlock_apply]
  · intro _ _ ht; simp [kineticProjector_mul_kineticVelMatrix_apply, ht.symm]
  · simp
private theorem one_kronecker_jVel_entry (A₀ : Matrix (Fin p) (Fin p) ℝ)
    (vel : Fin d → Fin k → ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)) (u : Fin p → ℝ)
    (i j : Fin d) (r c : Fin p) :
    ∑ s : Fin p, A₀ r s * jVelMatrix vel M u (i, s) (j, c) =
      ∑ l : Fin k, (vel i l * vel j l) * (A₀ * maxwellianBlock M u l) r c := by
  simp_rw [jVelMatrix_entry_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
private theorem one_kronecker_jFlux_entry (A₀ : Matrix (Fin p) (Fin p) ℝ)
    (flux : Fin d → (Fin p → ℝ) → (Fin p → ℝ)) (u : Fin p → ℝ) (i j : Fin d) (r c : Fin p) :
    ∑ s : Fin p, A₀ r s * jFluxMatrix flux u (i, s) (j, c) =
      (A₀ * fluxJacobian (flux i) u * fluxJacobian (flux j) u) r c := by
  simp_rw [jFluxMatrix_apply, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
private theorem one_kronecker_mul_dotProduct (A₀ : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) (W : Fin d × Fin p → ℝ) :
    W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * B) *ᵥ W) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin p, ∑ c : Fin p,
        W (i, r) * (∑ s : Fin p, A₀ r s * B (i, s) (j, c)) * W (j, c) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [one_kronecker_mul_entry, mul_assoc]

/-- Symmetry of `(I_d ⊗ A₀) (J_Λ - J_f)` under entropy symmetrizability. -/
theorem bouchut_symm (hA₀Sym : A₀.IsSymm)
    (hFSym : ∀ i : Fin d, (A₀ * fluxJacobian (flux i) u).IsSymm)
    (hMSym : ∀ l : Fin k, (A₀ * maxwellianBlock M u l).IsSymm) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * (jVelMatrix vel M u - jFluxMatrix flux u)).IsSymm := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.transpose_apply, Matrix.sub_apply, one_kronecker_mul_entry,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [one_kronecker_jVel_entry, one_kronecker_jVel_entry]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hml := congrFun (congrFun (hMSym l).eq r) c
    simp only [Matrix.transpose_apply] at hml; rw [hml, mul_comm (vel j l)]
  · have hmat : A₀ * fluxJacobian (flux j) u * fluxJacobian (flux i) u =
        (A₀ * fluxJacobian (flux i) u * fluxJacobian (flux j) u)ᵀ := by
      calc A₀ * fluxJacobian (flux j) u * fluxJacobian (flux i) u
          = (A₀ * fluxJacobian (flux j) u)ᵀ * fluxJacobian (flux i) u := by rw [(hFSym j).eq]
        _ = (fluxJacobian (flux j) u)ᵀ * (A₀ * fluxJacobian (flux i) u) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, hA₀Sym.eq]
        _ = (A₀ * fluxJacobian (flux i) u * fluxJacobian (flux j) u)ᵀ := by
            rw [Matrix.transpose_mul, (hFSym i).eq]
    rw [one_kronecker_jFlux_entry, one_kronecker_jFlux_entry]
    simpa [Matrix.transpose_apply] using congrFun (congrFun hmat c) r

section BouchutCore
variable (hFSym : ∀ i : Fin d, (A₀ * fluxJacobian (flux i) u).IsSymm)
  (hM : IsValidMaxwellian vel flux M) (hDiffM : DifferentiableAt ℝ M u)
  (hDiffF : ∀ i : Fin d, DifferentiableAt ℝ (flux i) u)
include hFSym hM hDiffM hDiffF

/-- Quadratic form identity for `(I_d ⊗ A₀) (J_Λ - J_f)` decomposing it into a sum of
Maxwellian-weighted quadratic forms `∑_l (Z_l - Y) ⬝ᵥ (A₀ M'_l(u)) (Z_l - Y)`. -/
theorem bouchut_quadratic_form (hA₀Sym : A₀.IsSymm) (W : Fin d × Fin p → ℝ) :
    let Z : Fin k → Fin p → ℝ := fun l ↦ ∑ i : Fin d, vel i l • (fun r ↦ W (i, r))
    let Y : Fin p → ℝ := ∑ j : Fin d, fluxJacobian (flux j) u *ᵥ (fun r ↦ W (j, r))
    W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * (jVelMatrix vel M u - jFluxMatrix flux u)) *ᵥ W) =
      ∑ l : Fin k, (Z l - Y) ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ (Z l - Y)) := by
  intro Z Y
  have hMsum : ∑ l : Fin k, A₀ * maxwellianBlock M u l = A₀ := by
    rw [← Matrix.mul_sum, sum_maxwellianBlock_eq_one hM hDiffM, Matrix.mul_one]
  have hFsum : ∀ i, ∑ l : Fin k, vel i l • (A₀ * maxwellianBlock M u l) =
      A₀ * fluxJacobian (flux i) u := fun i ↦ by
    simp_rw [← Matrix.mul_smul]
    rw [← Matrix.mul_sum, sum_vel_smul_maxwellianBlock_eq_fluxJacobian hM hDiffM i (hDiffF i)]
  have hQuadVel : ∑ l : Fin k, Z l ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ Z l) =
      W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * jVelMatrix vel M u) *ᵥ W) := by
    rw [one_kronecker_mul_dotProduct]
    have hL : (∑ l : Fin k, Z l ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ Z l)) =
        ∑ l, ∑ i, ∑ j, ∑ r, ∑ c,
          (vel i l * vel j l) * (W (i, r) * (A₀ * maxwellianBlock M u l) r c * W (j, c)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Z, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hL]; simp_rw [show ∀ i j r c, W (i, r) *
        (∑ s, A₀ r s * jVelMatrix vel M u (i, s) (j, c)) * W (j, c) =
        ∑ l, (vel i l * vel j l) * (W (i, r) * (A₀ * maxwellianBlock M u l) r c * W (j, c)) from
      fun i j r c ↦ by rw [one_kronecker_jVel_entry, Finset.mul_sum, Finset.sum_mul]
                       exact Finset.sum_congr rfl fun l _ ↦ by ring]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hQuadFlux : (∑ i : Fin d, (fun r ↦ W (i, r)) ⬝ᵥ ((A₀ * fluxJacobian (flux i) u) *ᵥ Y)) =
      W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * jFluxMatrix flux u) *ᵥ W) := by
    rw [one_kronecker_mul_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Y, Matrix.mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_mulVec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [← one_kronecker_jFlux_entry, ← mul_assoc, Finset.mul_sum]
  have hCross1 : ∑ l : Fin k, Z l ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ Y) =
      ∑ i : Fin d, (fun r ↦ W (i, r)) ⬝ᵥ ((A₀ * fluxJacobian (flux i) u) *ᵥ Y) := by
    simp only [Z, sum_dotProduct, smul_dotProduct, ← dotProduct_smul, ← Matrix.smul_mulVec]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [← dotProduct_sum, ← Matrix.sum_mulVec, hFsum i]
  have hCross2 : ∑ l : Fin k, Y ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ Z l) =
      ∑ i : Fin d, (fun r ↦ W (i, r)) ⬝ᵥ ((A₀ * fluxJacobian (flux i) u) *ᵥ Y) := by
    simp only [Z, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, ← Matrix.smul_mulVec]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hFsum i]
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← (hFSym i).eq, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hYY : ∑ l : Fin k, Y ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ Y) =
      ∑ i : Fin d, (fun r ↦ W (i, r)) ⬝ᵥ ((A₀ * fluxJacobian (flux i) u) *ᵥ Y) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hMsum]; simp only [Y, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    nth_rw 1 [← hA₀Sym.eq]; rw [← Matrix.transpose_mul, (hFSym i).eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib,
    hQuadVel, hCross1, hCross2, hYY, hQuadFlux, Matrix.mul_sub, Matrix.sub_mulVec]; ring

/-- Positive semidefiniteness of `(I_d ⊗ A₀) (J_Λ - J_f)` when
`∀ l, (A₀ M'_l(u)).PosSemidef`. -/
theorem bouchut_posSemidef (hA₀Sym : A₀.IsSymm)
    (hMPos : ∀ l : Fin k, (A₀ * maxwellianBlock M u l).PosSemidef) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ *
      (jVelMatrix vel M u - jFluxMatrix flux u)).PosSemidef := by
  have hSym := bouchut_symm (vel := vel) hA₀Sym hFSym (fun l ↦ (hMPos l).isHermitian.isSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun W ↦ ?_
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSym.eq
  · change 0 ≤ W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ *
      (jVelMatrix vel M u - jFluxMatrix flux u)) *ᵥ W)
    rw [bouchut_quadratic_form hFSym hM hDiffM hDiffF hA₀Sym W]
    exact Finset.sum_nonneg fun l _ ↦ (hMPos l).dotProduct_mulVec_nonneg _

section BouchutPosDef
variable (hA₀ : A₀.PosDef) (hMPos : ∀ l : Fin k, (A₀ * maxwellianBlock M u l).PosDef)
  (hInd : LinearIndependent ℝ (reducedMomentsMatrix p vel).row)
include hA₀ hMPos hInd

/-- Bouchut symmetrizability: `(I_d ⊗ A₀) (J_Λ - J_f)` is symmetric positive definite when
`A₀.PosDef`, `∀ i, (A₀ f'_i(u)).IsSymm`, `∀ l, (A₀ M'_l(u)).PosDef`, and the rows of the reduced
moments matrix `Q̄` are linearly independent. -/
theorem bouchut_posDef :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ * (jVelMatrix vel M u - jFluxMatrix flux u)).PosDef := by
  have hA₀Sym : A₀.IsSymm := hA₀.isHermitian.isSymm
  have hSym := bouchut_symm (vel := vel) hA₀Sym hFSym (fun l ↦ (hMPos l).isHermitian.isSymm)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun W hW ↦ ?_
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSym.eq
  · change 0 < W ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ *
      (jVelMatrix vel M u - jFluxMatrix flux u)) *ᵥ W)
    rw [bouchut_quadratic_form hFSym hM hDiffM hDiffF hA₀Sym W]
    let Z : Fin k → Fin p → ℝ := fun l ↦ ∑ i : Fin d, vel i l • (fun r ↦ W (i, r))
    let Y : Fin p → ℝ := ∑ j : Fin d, fluxJacobian (flux j) u *ᵥ (fun r ↦ W (j, r))
    have hNonneg : ∀ l, 0 ≤ (Z l - Y) ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ (Z l - Y)) :=
      fun l ↦ (hMPos l).posSemidef.dotProduct_mulVec_nonneg _
    by_contra hLe
    have hZeroSum := le_antisymm (not_lt.mp hLe) (Finset.sum_nonneg fun l _ ↦ hNonneg l)
    have hZY : ∀ l : Fin k, Z l = Y := fun l ↦ by
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hNonneg l').mp hZeroSum l
        (Finset.mem_univ l)
      by_contra hne
      linarith [show 0 < (Z l - Y) ⬝ᵥ ((A₀ * maxwellianBlock M u l) *ᵥ (Z l - Y)) by
        simpa using (hMPos l).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)]
    refine hW ?_; ext ⟨i, r⟩
    let g : ReducedMomentRow d p → ℝ := fun row ↦ match row with
      | Sum.inl c => if c = r then -(Y r) else 0 | Sum.inr (j, c) => if c = r then W (j, r) else 0
    have hg0 : ∑ row : ReducedMomentRow d p, g row • (reducedMomentsMatrix p vel).row row = 0 := by
      ext ⟨l, c⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h0 : (∑ s, g (Sum.inl s) * (reducedMomentsMatrix p vel).row (Sum.inl s) (l, c)) =
          if c = r then -(Y r) else 0 := by
        rw [Finset.sum_eq_single c]
        · simp [g, reducedMomentsMatrix_def, Matrix.row, kineticProjector_apply]
        · intro _ _ hs; simp [reducedMomentsMatrix_def, Matrix.row, kineticProjector_apply, hs]
        · simp
      have h1 : ∀ j, (∑ s, g (Sum.inr (j, s)) *
          (reducedMomentsMatrix p vel).row (Sum.inr (j, s)) (l, c)) =
          if c = r then W (j, r) * vel j l else 0 := fun j ↦ by
        rw [Finset.sum_eq_single c]
        · simp [g, reducedMomentsMatrix_def, Matrix.row,
            kineticProjector_mul_kineticVelMatrix_apply]
        · intro _ _ hs
          simp [reducedMomentsMatrix_def, Matrix.row, kineticProjector_mul_kineticVelMatrix_apply,
            hs]
        · simp
      simp_rw [h1, h0]; split_ifs with hcr
      · have hZl := congrFun (hZY l) r
        simp only [Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hZl
        linarith [show (∑ j : Fin d, W (j, r) * vel j l) = ∑ j : Fin d, vel j l * W (j, r) from
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
      · simp
    simpa [g] using (Fintype.linearIndependent_iff.mp hInd) g hg0 (Sum.inr (i, r))

/-- Invertibility `IsUnit (J_Λ - J_f)` deduced from Bouchut symmetrizability. -/
theorem bouchut_isUnit : IsUnit (jVelMatrix vel M u - jFluxMatrix flux u) := by
  have hDet : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A₀ *
      (jVelMatrix vel M u - jFluxMatrix flux u)).det ≠ 0 :=
    (bouchut_posDef hFSym hM hDiffM hDiffF hA₀ hMPos hInd).det_pos.ne'
  rw [Matrix.det_mul] at hDet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hDet))
end BouchutPosDef
end BouchutCore
end Bouchut

section BouchutSharpness

private noncomputable def constMulFin1CLM {α : Type*} (c : α → ℝ) : (Fin 1 → ℝ) →L[ℝ] (α → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v a ↦ c a * v 0, map_add' := fun _ _ ↦ by ext a; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext a; simp; ring }
private theorem hasFDerivAt_const_mul_fin1 {α : Type*} (c : α → ℝ) (u : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ ↦ fun a ↦ c a * x 0) (constMulFin1CLM c) u :=
  (constMulFin1CLM c).hasFDerivAt
private theorem fderiv_const_mul_fin1 {α : Type*} (c : α → ℝ) (u : Fin 1 → ℝ) :
    fderiv ℝ (fun x : Fin 1 → ℝ ↦ fun a ↦ c a * x 0) u = constMulFin1CLM c :=
  (hasFDerivAt_const_mul_fin1 c u).fderiv
private theorem differentiableAt_scalar_fin1 (a : ℝ) (u : Fin 1 → ℝ) :
    DifferentiableAt ℝ (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ a * x 0) u :=
  (hasFDerivAt_const_mul_fin1 (fun _ : Fin 1 ↦ a) u).differentiableAt
private theorem posDef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 < M 0 0) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; rfl) ?_
  intro x hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; obtain rfl := Fin.eq_zero i; exact h0)
  rw [show star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 by simp [dotProduct, Matrix.mulVec]; ring]
  exact mul_pos h (sq_pos_of_ne_zero hx0)
private theorem isSymm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsSymm := by
  ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c; rfl
private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem fin1_id_jDiff_not_posDef_isUnit {k : ℕ} (vel : Fin 1 → Fin k → ℝ)
    (M : (Fin 1 → ℝ) → (Fin k × Fin 1 → ℝ)) (u : Fin 1 → ℝ)
    (hsum : ∑ l : Fin k, (vel 0 l * vel 0 l) * maxwellianBlock M u l 0 0 = 1) :
    let flux : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ v _ ↦ v 0
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ¬ ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A₀ * (jVelMatrix vel M u - jFluxMatrix flux u)).PosDef ∧
      ¬ IsUnit (jVelMatrix vel M u - jFluxMatrix flux u) := by
  intro flux A₀
  have hFJ : fluxJacobian (flux 0) u = 1 := by
    ext r c; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c
    rw [fluxJacobian_apply, show flux 0 = fun x (_ : Fin 1) ↦ (1 : ℝ) * x 0 by ext x r; simp [flux],
      fderiv_const_mul_fin1]; simp [constMulFin1CLM]
  have hJ0 : jVelMatrix vel M u - jFluxMatrix flux u = 0 := by
    ext ⟨i, r⟩ ⟨j, c⟩; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c
    rw [Matrix.sub_apply, Matrix.zero_apply, jVelMatrix_entry_eq, jFluxMatrix_apply, hFJ, hsum]
    simp
  rw [hJ0, Matrix.mul_zero]
  exact ⟨fun hpd ↦ by
      have := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
        (fun h ↦ by simpa using congrFun h (0, 0)); simp at this,
    fun hu ↦ by have := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero; simp at this⟩

/-- Sharpness counterexample: when `A₀ M'_l(u)` is only `PosSemidef` (not `PosDef`), even with
`LinearIndependent ℝ Q̄.row`, `(I_d ⊗ A₀)(J_Λ - J_f)` can be `PosSemidef` while failing
`PosDef` and `IsUnit`. -/
theorem bouchut_posSemidef_not_posDef_example :
    let vel : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
    let flux : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ u _ ↦ u 0
    let M : (Fin 1 → ℝ) → (Fin 2 × Fin 1 → ℝ) := fun u ⟨l, _⟩ ↦ if l = 0 then 0 else u 0
    let u : Fin 1 → ℝ := fun _ ↦ 0; let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    A₀.PosDef ∧ (∀ i, (A₀ * fluxJacobian (flux i) u).IsSymm) ∧ IsValidMaxwellian vel flux M ∧
      DifferentiableAt ℝ M u ∧ (∀ i, DifferentiableAt ℝ (flux i) u) ∧
      (∀ l, (A₀ * maxwellianBlock M u l).PosSemidef) ∧
      LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A₀ *
        (jVelMatrix vel M u - jFluxMatrix flux u)).PosSemidef ∧
      ¬ ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A₀ *
        (jVelMatrix vel M u - jFluxMatrix flux u)).PosDef ∧
      ¬ IsUnit (jVelMatrix vel M u - jFluxMatrix flux u) := by
  intro vel flux M u A₀
  have hA₀ : A₀.PosDef := posDef_fin1 (by norm_num [A₀])
  let cM : Fin 2 × Fin 1 → ℝ := fun ⟨l, _⟩ ↦ if l = 0 then 0 else 1
  have hMeq : M = fun x a ↦ cM a * x 0 := by ext x ⟨l, r⟩; simp [M, cM]
  have hDiffM : DifferentiableAt ℝ M u :=
    hMeq ▸ (hasFDerivAt_const_mul_fin1 cM u).differentiableAt
  have hDiffF : ∀ i : Fin 1, DifferentiableAt ℝ (flux i) u := fun _ ↦ by
    simpa [flux] using differentiableAt_scalar_fin1 1 u
  have hValid : IsValidMaxwellian vel flux M := by
    rw [isValidMaxwellian_iff]; refine ⟨fun x ↦ ?_, fun x i ↦ ?_⟩
    · ext r; obtain rfl := Fin.eq_zero r; simp [M]
    · ext r; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero i; simp [vel, flux, M]
  have hMblock : ∀ l : Fin 2, maxwellianBlock M u l =
      if l = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun l ↦ by
    ext r c'; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c'
    rw [maxwellianBlock_apply, maxwellianJacobian_apply, hMeq, fderiv_const_mul_fin1]
    rcases fin2_cases l with rfl | rfl <;> simp [constMulFin1CLM, cM]
  have hMPos : ∀ l : Fin 2, (A₀ * maxwellianBlock M u l).PosSemidef := fun l ↦ by
    rcases fin2_cases l with rfl | rfl
    · simp only [hMblock 0, ite_true, Matrix.mul_zero]
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext r c; rfl) (fun _ ↦ by simp)
    · simpa [hMblock 1] using hA₀.posSemidef
  have hFSym : ∀ i : Fin 1, (A₀ * fluxJacobian (flux i) u).IsSymm := fun _ ↦ isSymm_fin1 _
  have hInd : LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row := by
    rw [Fintype.linearIndependent_iff]; intro g hg row
    have h0 := congrFun hg (0, 0); have h1 := congrFun hg (1, 0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, reducedMomentsMatrix_def,
      Matrix.row, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, kineticProjector_apply,
      firstOrderBlock_apply, kineticProjector_mul_kineticVelMatrix_apply, ite_true, vel,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases row with r | ⟨i, r⟩
    · obtain rfl := Fin.eq_zero r; linarith
    · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero r; linarith
  obtain ⟨hNotPD, hNotU⟩ :=
    fin1_id_jDiff_not_posDef_isUnit vel M u (by simp_rw [hMblock]; simp [vel])
  exact ⟨hA₀, hFSym, hValid, hDiffM, hDiffF, hMPos, hInd,
    bouchut_posSemidef hFSym hValid hDiffM hDiffF hA₀.isHermitian.isSymm hMPos, hNotPD, hNotU⟩

/-- Sharpness counterexample: when `LinearIndependent ℝ Q̄.row` fails, even if all
`(A₀ M'_l(u)).PosDef`, `(I_d ⊗ A₀)(J_Λ - J_f)` can fail `PosDef` and `IsUnit`. -/
theorem bouchut_dependent_not_posDef_example :
    let vel : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let flux : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ u _ ↦ u 0
    let M : (Fin 1 → ℝ) → (Fin 1 × Fin 1 → ℝ) := fun u _ ↦ u 0
    let u : Fin 1 → ℝ := fun _ ↦ 0; let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    A₀.PosDef ∧ (∀ i, (A₀ * fluxJacobian (flux i) u).IsSymm) ∧ IsValidMaxwellian vel flux M ∧
      DifferentiableAt ℝ M u ∧ (∀ i, DifferentiableAt ℝ (flux i) u) ∧
      (∀ l, (A₀ * maxwellianBlock M u l).PosDef) ∧
      ¬ LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row ∧
      ¬ ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ A₀ *
        (jVelMatrix vel M u - jFluxMatrix flux u)).PosDef ∧
      ¬ IsUnit (jVelMatrix vel M u - jFluxMatrix flux u) := by
  intro vel flux M u A₀
  have hA₀ : A₀.PosDef := posDef_fin1 (by norm_num [A₀])
  let c11 : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
  have hMeq : M = fun x a ↦ c11 a * x 0 := by ext x wr; simp [M, c11]
  have hMblock : ∀ l : Fin 1, maxwellianBlock M u l = 1 := fun l ↦ by
    ext r c; obtain rfl := Fin.eq_zero l; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero c
    rw [maxwellianBlock_apply, maxwellianJacobian_apply, hMeq, fderiv_const_mul_fin1]
    simp [constMulFin1CLM, c11]
  have hNotInd : ¬ LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row := fun hInd ↦ by
    let g : ReducedMomentRow 1 1 → ℝ := fun row ↦ match row with | Sum.inl _ => 1 | Sum.inr _ => -1
    have hg0 : ∑ row : ReducedMomentRow 1 1, g row • (reducedMomentsMatrix 1 vel).row row = 0 := by
      ext ⟨l, c⟩; obtain rfl := Fin.eq_zero l; obtain rfl := Fin.eq_zero c
      simp [g, reducedMomentsMatrix_def, Matrix.row, Fintype.sum_sum_type, Fintype.sum_prod_type,
        kineticProjector_mul_kineticVelMatrix_apply, vel]
    have h10 := (Fintype.linearIndependent_iff.mp hInd) g hg0 (Sum.inl 0); simp [g] at h10
  obtain ⟨hNotPD, hNotU⟩ :=
    fin1_id_jDiff_not_posDef_isUnit vel M u (by simp_rw [hMblock]; simp [vel])
  exact ⟨hA₀, fun _ ↦ isSymm_fin1 _, by
      rw [isValidMaxwellian_iff]; refine ⟨fun x ↦ ?_, fun x i ↦ ?_⟩
      · ext r; obtain rfl := Fin.eq_zero r; simp [M]
      · ext r; obtain rfl := Fin.eq_zero r; obtain rfl := Fin.eq_zero i; simp [vel, flux, M],
    hMeq ▸ (hasFDerivAt_const_mul_fin1 c11 u).differentiableAt,
    fun _ ↦ by simpa [flux] using differentiableAt_scalar_fin1 1 u,
    fun l ↦ by rw [hMblock l, Matrix.mul_one]; exact hA₀, hNotInd, hNotPD, hNotU⟩
end BouchutSharpness

/-! #### Diffusive Knudsen Estimate, High-Order Moments Cascade, and Regularization -/

section CascadeAndRegularization

/-- Diffusive Knudsen number estimate `‖D‖ / (‖Λ‖ ℓ)`. -/
noncomputable def diffusiveKnudsenEstimate (normD normLambda ℓ : ℝ) : ℝ := normD / (normLambda * ℓ)
lemma diffusiveKnudsenEstimate_def (a b c : ℝ) : diffusiveKnudsenEstimate a b c = a / (b * c) := by
  rfl
@[simp, grind =] lemma diffusiveKnudsenEstimate_apply (a b c : ℝ) :
    diffusiveKnudsenEstimate a b c = a / (b * c) := by rfl
/-- Inverse scaling in characteristic kinetic speed `‖Λ‖`. -/
theorem diffusiveKnudsenEstimate_smul_vel (normD c normLambda ℓ : ℝ) :
    diffusiveKnudsenEstimate normD (c * normLambda) ℓ =
      c⁻¹ * diffusiveKnudsenEstimate normD normLambda ℓ := by
  simp only [diffusiveKnudsenEstimate_apply]; ring
/-- Increasing the characteristic kinetic speed `‖Λ‖` decreases the diffusive Knudsen estimate. -/
theorem diffusiveKnudsenEstimate_antitone_vel {normD ℓ Λ₁ Λ₂ : ℝ}
    (hD : 0 ≤ normD) (hℓ : 0 < ℓ) (hΛ₁ : 0 < Λ₁) (hle : Λ₁ ≤ Λ₂) :
    diffusiveKnudsenEstimate normD Λ₂ ℓ ≤ diffusiveKnudsenEstimate normD Λ₁ ℓ :=
  div_le_div_of_nonneg_left hD (mul_pos hΛ₁ hℓ) (mul_le_mul_of_nonneg_right hle hℓ.le)
/-- Arbitrary smallness of the diffusive Knudsen estimate for sufficiently large kinetic speed. -/
theorem diffusiveKnudsenEstimate_eventually_lt {normD ℓ δ : ℝ}
    (hD : 0 ≤ normD) (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ normLambda ≥ Λ₀, diffusiveKnudsenEstimate normD normLambda ℓ < δ := by
  refine ⟨normD / (δ * ℓ) + 1, by positivity, fun normLambda hΛ ↦ ?_⟩
  have h1 : 0 < normLambda := by linarith [show 0 ≤ normD / (δ * ℓ) by positivity, hΛ]
  rw [diffusiveKnudsenEstimate_apply, div_lt_iff₀ (mul_pos h1 hℓ)]
  have := (div_lt_iff₀ (mul_pos hδ hℓ)).mp (lt_of_lt_of_le (lt_add_one _) hΛ); linarith

section HighMoments
variable {d h k p : ℕ} {vel : Fin d → Fin k → ℝ} {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
  {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {normLambda ℓ ε : ℝ}
  (hk : 1 + d + h = k) (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
include hQ
/-- High-order moments cascade for invertible collision matrix `Ω`:
`ℍ F = ℍ M(ℙ F) - (ε ℓ / (‖Λ‖ α)) (ℍ F_t + ∑_j ℍ Λ_j F_{x_j})`. -/
theorem highMoment_cascade_eq (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F F_t : Fin k × Fin p → ℝ} {F_x : Fin d → Fin k × Fin p → ℝ}
    (hInv : F = M (kineticProjector k p *ᵥ F) - (ε * ℓ / normLambda) •
      (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) *ᵥ
        (F_t + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ F_x j))) :
    H *ᵥ F = H *ᵥ M (kineticProjector k p *ᵥ F) - (ε * ℓ / (normLambda * α)) •
      (H *ᵥ F_t + ∑ j : Fin d, (H * kineticVelMatrix p (vel j)) *ᵥ F_x j) := by
  nth_rw 1 [hInv]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    highMoment_mul_collisionMatrix hk hQ α⁻¹ C_tilde⁻¹, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sum, smul_smul]; simp_rw [Matrix.mulVec_mulVec]; congr 2; ring
/-- Differentiable spacetime field form of the high-order moments cascade. -/
theorem highMoment_cascade_hasFDerivAt (α : ℝ) (C_tilde : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F : ℝ × (Fin d → ℝ) → Fin k × Fin p → ℝ} {DF : ℝ × (Fin d → ℝ) →L[ℝ] (Fin k × Fin p → ℝ)}
    {t : ℝ} {x : Fin d → ℝ} (hDF : HasFDerivAt F DF (t, x))
    (hInv : F (t, x) = M (kineticProjector k p *ᵥ F (t, x)) - (ε * ℓ / normLambda) •
      (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ C_tilde⁻¹) *ᵥ
        (DF (1, 0) + ∑ j : Fin d, kineticVelMatrix p (vel j) *ᵥ DF (0, Pi.single j 1)))) :
    let HMap := H.toLin'.toContinuousLinearMap
    HasFDerivAt (fun tx ↦ H *ᵥ F tx) (HMap.comp DF) (t, x) ∧
      H *ᵥ F (t, x) = H *ᵥ M (kineticProjector k p *ᵥ F (t, x)) - (ε * ℓ / (normLambda * α)) •
        ((HMap.comp DF) (1, 0) +
          ∑ j : Fin d, (H * kineticVelMatrix p (vel j)) *ᵥ DF (0, Pi.single j 1)) := by
  intro HMap; refine ⟨?_,
    (by simpa [HMap, Matrix.toLin'_apply'] using highMoment_cascade_eq hk hQ α C_tilde hInv)⟩
  convert HMap.hasFDerivAt.comp (t, x) hDF using 1; ext tx; simp [HMap, Matrix.toLin'_apply']
/-- Regularized collision models enforce exact high-order moment relaxation `ℍ F = ℍ M(ℙ F)`. -/
theorem highMoment_regCollisionInv_eq (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F G : Fin k × Fin p → ℝ}
    (hInv : F = M (kineticProjector k p *ᵥ F) -
      (ε * ℓ / normLambda) • (regCollisionInv hk (momentsMatrix vel H) C_tilde_inv *ᵥ G)) :
    H *ᵥ F = H *ᵥ M (kineticProjector k p *ᵥ F) := by
  nth_rw 1 [hInv]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    highMoment_mul_regCollisionInv hk hQ C_tilde_inv, Matrix.zero_mulVec, smul_zero, sub_zero]
/-- Regularized collision models with `ℍ M(ℙ F) = 0` satisfy `ℍ F = 0`. -/
theorem highMoment_regCollisionInv_eq_zero (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {F G : Fin k × Fin p → ℝ}
    (hInv : F = M (kineticProjector k p *ᵥ F) -
      (ε * ℓ / normLambda) • (regCollisionInv hk (momentsMatrix vel H) C_tilde_inv *ᵥ G))
    (hHM : H *ᵥ M (kineticProjector k p *ᵥ F) = 0) : H *ᵥ F = 0 :=
  (highMoment_regCollisionInv_eq hk hQ C_tilde_inv hInv).trans hHM
end HighMoments

/-- For `p > 0`, the regularized matrix `regCollisionInv` is never invertible. -/
theorem regCollisionInv_not_isUnit {d h k p : ℕ} (hk : 1 + d + h = k) (hp : 0 < p)
    {Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ} (hQ : IsInvertibleMomentsMatrix hk Q)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    ¬ IsUnit (regCollisionInv hk Q C_tilde_inv) := by
  intro ⟨u, hu⟩
  let e0 : MomentRow d h p → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl r) => if r = ⟨0, hp⟩ then 1 else 0 | _ => 0
  let v : Fin k × Fin p → ℝ := momentsInv hk Q *ᵥ e0
  have hQv : Q *ᵥ v = e0 := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, momentsMatrix_mul_inv hk hQ, Matrix.one_mulVec]
  have hRe0 : regCollisionInvBlock d h p C_tilde_inv *ᵥ e0 = 0 := by
    ext row; rw [regCollisionInvBlock_def, Matrix.mulVec, dotProduct]
    rcases row with (r | ⟨i, r⟩) | ⟨l, r⟩ <;> refine Finset.sum_eq_zero fun col _ ↦ ?_ <;>
      rcases col with (c | jc) | lc <;> simp [e0]
  have hv0 : v = 0 := by
    have h1 : v = u⁻¹.val *ᵥ (regCollisionInv hk Q C_tilde_inv *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
    rw [h1, regCollisionInv_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv, hRe0,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have h0 := congrFun (hQv.symm.trans (by rw [hv0, Matrix.mulVec_zero])) (Sum.inl (Sum.inl ⟨0, hp⟩))
  simp [e0] at h0

end CascadeAndRegularization

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness: a four-wave two-dimensional advection model with `A₀ = 1` and
`D = I` simultaneously satisfies invertible `Q`, `LinearIndependent ℝ Q̄.row`, `IsValidMaxwellian`,
`H M(u) = 0`, Bouchut positive definiteness and invertibility of `J_Λ - J_f`, invertible `Ω`,
exact calibration `(ε ℓ / ‖Λ‖) C̃⁻¹ (J_Λ - J_f) = D`, and non-invertible `regCollisionInv`. -/
theorem chapmanEnskog_nonvacuous :
    let hk : 1 + 2 + 1 = 4 := by omega
    let vel : Fin 2 → Fin 4 → ℝ := fun i ↦
      match i.val with | 0 => ![-10, 10, 0, 0] | _ => ![0, 0, -10, 10]
    let flux : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun i u _ ↦
      match i.val with | 0 => u 0 | _ => 2 * u 0
    let w : Fin 4 → ℝ := ![1 / 5, 3 / 10, 3 / 20, 7 / 20]
    let M : (Fin 1 → ℝ) → (Fin 4 × Fin 1 → ℝ) := fun u ⟨l, _⟩ ↦ w l * u 0
    let H : Matrix (Fin 1 × Fin 1) (Fin 4 × Fin 1) ℝ :=
      Matrix.of fun _ ⟨l, _⟩ ↦ if l.val < 2 then 1 else -1
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1; let u : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 10; let ε : ℝ := 1 / 10; let ℓ : ℝ := 1; let normLambda : ℝ := 10
    let D : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    IsInvertibleMomentsMatrix hk (momentsMatrix vel H) ∧
      LinearIndependent ℝ (reducedMomentsMatrix 1 vel).row ∧
      IsValidMaxwellian vel flux M ∧ (∀ v, H *ᵥ M v = 0) ∧
      DifferentiableAt ℝ M u ∧ (∀ i, DifferentiableAt ℝ (flux i) u) ∧
      A₀.PosDef ∧ (∀ i, (A₀ * fluxJacobian (flux i) u).IsSymm) ∧
      (∀ l, (A₀ * maxwellianBlock M u l).PosDef) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A₀ * (jVelMatrix vel M u - jFluxMatrix flux u)).PosDef ∧
      IsUnit (jVelMatrix vel M u - jFluxMatrix flux u) ∧
      (∃ C_tilde : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ, IsUnit C_tilde ∧
        IsUnit (collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock 2 1 1 α C_tilde)) ∧
        (ε * ℓ / normLambda) • (C_tilde⁻¹ * (jVelMatrix vel M u - jFluxMatrix flux u)) = D ∧
        ¬ IsUnit (regCollisionInv hk (momentsMatrix vel H) C_tilde⁻¹)) := by
  intro hk vel flux w M H A₀ u α ε ℓ normLambda D
  have hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H) := by
    rw [isInvertibleMomentsMatrix_iff_det_ne_zero, momentsDet_def]
    let e4 : Fin 4 × Fin 1 ≃ Fin 4 :=
      ⟨Prod.fst, fun i ↦ (i, 0), fun ⟨_, j⟩ ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩
    let MZ : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![1, 1, 1, 1], ![-10, 10, 0, 0], ![0, 0, -10, 10], ![1, 1, -1, -1]]
    have h1 : (momentsMatrixSq hk (momentsMatrix vel H)).reindex e4 e4 =
        (Int.castRingHom ℝ).mapMatrix MZ := by
      have hr0 : (momentRowEquiv hk).symm ((0 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inl 0) : MomentRow 2 1 1) := momentRowEquiv_symm_zero hk 0
      have hr1 : (momentRowEquiv hk).symm ((1 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inr (0, 0)) : MomentRow 2 1 1) := momentRowEquiv_symm_first hk 0 0
      have hr2 : (momentRowEquiv hk).symm ((2 : Fin 4), (0 : Fin 1)) =
          (Sum.inl (Sum.inr (1, 0)) : MomentRow 2 1 1) := momentRowEquiv_symm_first hk 1 0
      have hr3 : (momentRowEquiv hk).symm ((3 : Fin 4), (0 : Fin 1)) =
          (Sum.inr (0, 0) : MomentRow 2 1 1) := momentRowEquiv_symm_high hk 0 0
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [momentsMatrixSq_def, momentsMatrix_def, reducedMomentsMatrix_def,
          firstOrderBlock_def, hr0, hr1, hr2, hr3, vel, H, MZ, e4, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_four]
    rw [show (momentsMatrixSq hk (momentsMatrix vel H)).det = 800 by
      rw [← Matrix.det_reindex_self e4 (momentsMatrixSq hk _), h1, ← RingHom.map_det,
        show MZ.det = 800 by decide]; norm_num]; norm_num
  have hInd := (linearIndependent_reducedMomentsMatrix_of_isInvertible hk hQ).1
  have hM : IsValidMaxwellian vel flux M := by
    rw [isValidMaxwellian_iff]; refine ⟨fun x ↦ ?_, fun x i ↦ ?_⟩
    · ext r; obtain rfl := Fin.eq_zero r; simp [M, w, Fin.sum_univ_four]; ring
    · ext r; obtain rfl := Fin.eq_zero r
      rcases fin2_cases i with rfl | rfl <;> simp [vel, flux, M, w, Fin.sum_univ_four] <;> ring
  let cM : Fin 4 × Fin 1 → ℝ := fun ⟨l, _⟩ ↦ w l
  have hDiffM : DifferentiableAt ℝ M u := (hasFDerivAt_const_mul_fin1 cM u).differentiableAt
  have hDiffF : ∀ i : Fin 2, DifferentiableAt ℝ (flux i) u := fun i ↦ by
    have h := differentiableAt_scalar_fin1 (if i = 0 then 1 else 2) u
    rcases fin2_cases i with rfl | rfl <;> simpa [flux] using h
  have hA₀ : A₀.PosDef := posDef_fin1 (by norm_num [A₀])
  have hFSym : ∀ i : Fin 2, (A₀ * fluxJacobian (flux i) u).IsSymm := fun _ ↦ isSymm_fin1 _
  have hMPos : ∀ l : Fin 4, (A₀ * maxwellianBlock M u l).PosDef := fun l ↦ posDef_fin1 <| by
    have hMb : maxwellianBlock M u l 0 0 = w l := by
      rw [maxwellianBlock_apply, maxwellianJacobian_apply,
        show M = fun x a ↦ cM a * x 0 from rfl, fderiv_const_mul_fin1]; simp [constMulFin1CLM, cM]
    simp only [A₀, Matrix.one_mul, hMb]; fin_cases l <;> norm_num [w]
  have hUnitJ := bouchut_isUnit hFSym hM hDiffM hDiffF hA₀ hMPos hInd
  let J := jVelMatrix vel M u - jFluxMatrix flux u; let C_tilde := (ε * ℓ / normLambda) • J
  have hc : ε * ℓ / normLambda ≠ 0 := by norm_num [ε, ℓ, normLambda]
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hUnitJ
  have hUnitC : IsUnit C_tilde := (Matrix.isUnit_iff_isUnit_det C_tilde).mpr <|
    isUnit_iff_ne_zero.mpr <| by
      rw [Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero _ hc) hJdet.ne_zero
  have hCinv : C_tilde⁻¹ = (ε * ℓ / normLambda)⁻¹ • J⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv J hJdet]
  exact ⟨hQ, hInd, hM, fun v ↦ by
      ext lr; fin_cases lr
      simp [Matrix.mulVec, dotProduct, H, M, w, Fintype.sum_prod_type, Fin.sum_univ_four]; ring,
    hDiffM, hDiffF, hA₀, hFSym, hMPos, bouchut_posDef hFSym hM hDiffM hDiffF hA₀ hMPos hInd,
    hUnitJ, ⟨C_tilde, hUnitC, isUnit_collisionMatrix hk hQ (α := α) (by norm_num [α]) hUnitC, by
      rw [hCinv, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul J hJdet],
      regCollisionInv_not_isUnit hk (by decide) hQ C_tilde⁻¹⟩⟩

end NonVacuity

end Papers.arxiv_2312_16323
