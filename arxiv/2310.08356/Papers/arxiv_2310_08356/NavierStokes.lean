module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import Papers.arxiv_2310_08356.CollisionMatrix
public import Papers.arxiv_2310_08356.TimeSpaceDiscretization
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Compressible Navier–Stokes Model and Entropy Symmetrization

Formalization of Section 6.1 of Wissocq and Abgrall (`arXiv:2310.08356v1`), establishing the
thermodynamic entropy symmetrization, spectral properties, Fréchet-derivative links,
Clausius–Duhem entropy inequality, singular-`D` scaled inverse-collision spectrum, Lobatto IIIC
DeC stage invertibility (`IIIC2`, `IIIC4`, `IIIC6`), and joint two-wave collision-matrix
well-posedness for the one-dimensional compressible Navier–Stokes system, under standard Lean
axioms (Sections 6.2–6.3 are formalized in `NavierStokesAcoustics` and `NavierStokesShock`).

## Main declarations
- `IsPhysicalNSState`, `nsPrandtl`, `nsKnudsen`, `nsStateFrame`, `nsEntropyVar`,
  `nsEntropyFlux`, `nsTwoWaveOmegaInv`.
- `eulerPressure_eq_mul_internalEnergy`, `nsDiffMatrix_lowerTriangular`, `nsDiffMatrix_spectrum`,
  `nsDiffMatrix_eq_conj_diagonal`, `hasFDerivAt_eulerFlux`, `hasFDerivAt_nsConvexEntropy`,
  `hasFDerivAt_nsEntropyFlux`, `hasFDerivAt_nsEntropyVar`, `ns_clausius_duhem_inequality`,
  `nsEntropyHessian_posDef`, `nsEntropyHessian_mul_eulerFluxJacobian_isSymm`,
  `nsEntropyHessian_inv`, `nsDiffMatrix_mul_nsEntropyHessian_inv`,
  `nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef`, `nsDiffMatrix_diagonalizable_via_entropy`,
  `eulerFluxJacobian_diagonalization`, `eulerFluxJacobian_spectrum`,
  `eulerFluxJacobian_spectralRadius`, `ns_twoWave_collision_wellPosed`,
  `ns_eps_inv_collisionMatrix_spectrum_nonneg`, `ns_lobattoIIIC2_stage_invertible`,
  `ns_lobattoIIIC4_stage_invertible`, `ns_lobattoIIIC6_stage_invertible`,
  `ns_lobattoIIIC2_dec_solve_via_inv`, `ns_lobattoIIIC4_dec_solve_via_inv`,
  `ns_lobattoIIIC6_dec_solve_via_inv`, `ns_lobattoIIIA2_stage_singular`,
  `ns_lobattoIIIA4_stage_singular`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Section 2, 3.3, 4.1.2, and
  6.1, lines 122–139, 599–610, 761–773, 1507–1541).
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Kronecker Matrix MatrixOrder Topology

/-! ### Private Linear-Algebra and Calculus Helpers -/

section Helpers

private lemma fin3_eq_iff {α : Type*} (f g : Fin 3 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma range_vec3 {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = {a, b, c} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private noncomputable def rowCLM (r : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 3, r j • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j

private lemma rowCLM_apply (r h : Fin 3 → ℝ) : rowCLM r h = r ⬝ᵥ h := by
  simp only [rowCLM, dotProduct, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]

private lemma rowCLM_add (r₁ r₂ : Fin 3 → ℝ) : rowCLM (r₁ + r₂) = rowCLM r₁ + rowCLM r₂ := by
  ext h; simp only [rowCLM_apply, add_apply, add_dotProduct]

private lemma rowCLM_sub (r₁ r₂ : Fin 3 → ℝ) : rowCLM (r₁ - r₂) = rowCLM r₁ - rowCLM r₂ := by
  ext h; simp only [rowCLM_apply, sub_apply, sub_dotProduct]

private lemma rowCLM_smul (c : ℝ) (r : Fin 3 → ℝ) : rowCLM (c • r) = c • rowCLM r := by
  ext h; simp only [rowCLM_apply, smul_apply, smul_dotProduct, smul_eq_mul]

private lemma proj_comp_mulVecLin (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
      A.mulVecLin.toContinuousLinearMap = rowCLM (A i) := by
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, rowCLM_apply]

private lemma hasFDerivAt_coord0 (u : Fin 3 → ℝ) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 0) (rowCLM ![1, 0, 0]) u := by
  have h : rowCLM ![1, 0, 0] =
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0 := by
    ext x; simp [rowCLM_apply, dotProduct, Fin.sum_univ_three]
  rw [h]
  exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (u : Fin 3 → ℝ) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1) (rowCLM ![0, 1, 0]) u := by
  have h : rowCLM ![0, 1, 0] =
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1 := by
    ext x; simp [rowCLM_apply, dotProduct, Fin.sum_univ_three]
  rw [h]
  exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).hasFDerivAt

private lemma hasFDerivAt_coord2 (u : Fin 3 → ℝ) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2) (rowCLM ![0, 0, 1]) u := by
  have h : rowCLM ![0, 0, 1] =
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2 := by
    ext x; simp [rowCLM_apply, dotProduct, Fin.sum_univ_three]
  rw [h]
  exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2).hasFDerivAt

private lemma hasFDerivAt_add_rowCLM {g₁ g₂ : (Fin 3 → ℝ) → ℝ} {r₁ r₂ : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (h₁ : HasFDerivAt g₁ (rowCLM r₁) u) (h₂ : HasFDerivAt g₂ (rowCLM r₂) u) :
    HasFDerivAt (fun w ↦ g₁ w + g₂ w) (rowCLM (r₁ + r₂)) u := by
  rw [rowCLM_add]; exact h₁.add h₂

private lemma hasFDerivAt_sub_rowCLM {g₁ g₂ : (Fin 3 → ℝ) → ℝ} {r₁ r₂ : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (h₁ : HasFDerivAt g₁ (rowCLM r₁) u) (h₂ : HasFDerivAt g₂ (rowCLM r₂) u) :
    HasFDerivAt (fun w ↦ g₁ w - g₂ w) (rowCLM (r₁ - r₂)) u := by
  rw [rowCLM_sub]; exact h₁.sub h₂

private lemma hasFDerivAt_const_mul_rowCLM (c : ℝ) {g : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (hg : HasFDerivAt g (rowCLM r) u) :
    HasFDerivAt (fun w ↦ c * g w) (rowCLM (c • r)) u := by
  rw [rowCLM_smul]; exact hg.const_mul c

private lemma hasFDerivAt_neg_rowCLM {g : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (hg : HasFDerivAt g (rowCLM r) u) :
    HasFDerivAt (fun w ↦ -g w) (rowCLM ((-1 : ℝ) • r)) u := by
  rw [rowCLM_smul, neg_one_smul]; exact hg.neg

private lemma hasFDerivAt_mul_rowCLM {g₁ g₂ : (Fin 3 → ℝ) → ℝ} {r₁ r₂ : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (h₁ : HasFDerivAt g₁ (rowCLM r₁) u) (h₂ : HasFDerivAt g₂ (rowCLM r₂) u) :
    HasFDerivAt (fun w ↦ g₁ w * g₂ w) (rowCLM (g₂ u • r₁ + g₁ u • r₂)) u := by
  have heq : rowCLM (g₂ u • r₁ + g₁ u • r₂) = g₁ u • rowCLM r₂ + g₂ u • rowCLM r₁ := by
    ext x
    simp only [rowCLM_apply, add_apply, smul_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact h₁.mul h₂

private lemma hasFDerivAt_inv_rowCLM {g : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ} {u : Fin 3 → ℝ}
    (hg : HasFDerivAt g (rowCLM r) u) (h0 : g u ≠ 0) :
    HasFDerivAt (fun w ↦ (g w)⁻¹) (rowCLM ((-(g u ^ 2)⁻¹) • r)) u := by
  rw [rowCLM_smul]
  exact (hasDerivAt_inv h0).comp_hasFDerivAt u hg

private lemma hasFDerivAt_div_rowCLM {g₁ g₂ : (Fin 3 → ℝ) → ℝ} {r₁ r₂ : Fin 3 → ℝ}
    {u : Fin 3 → ℝ} (h₁ : HasFDerivAt g₁ (rowCLM r₁) u) (h₂ : HasFDerivAt g₂ (rowCLM r₂) u)
    (h₂0 : g₂ u ≠ 0) :
    HasFDerivAt (fun w ↦ g₁ w / g₂ w)
      (rowCLM ((g₂ u)⁻¹ • r₁ - (g₁ u / g₂ u ^ 2) • r₂)) u := by
  simp only [div_eq_mul_inv]
  convert hasFDerivAt_mul_rowCLM h₁ (hasFDerivAt_inv_rowCLM h₂ h₂0) using 2
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_log_rowCLM {g : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ} {u : Fin 3 → ℝ}
    (hg : HasFDerivAt g (rowCLM r) u) (h0 : g u ≠ 0) :
    HasFDerivAt (fun w ↦ Real.log (g w)) (rowCLM ((g u)⁻¹ • r)) u := by
  rw [rowCLM_smul]
  exact (Real.hasDerivAt_log h0).comp_hasFDerivAt u hg

private lemma hasFDerivAt_rpow_rowCLM {g : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ} {u : Fin 3 → ℝ}
    (γ : ℝ) (hg : HasFDerivAt g (rowCLM r) u) (h0 : g u ≠ 0) :
    HasFDerivAt (fun w ↦ (g w) ^ γ) (rowCLM ((γ * (g u) ^ (γ - 1)) • r)) u := by
  rw [rowCLM_smul]
  exact (Real.hasDerivAt_rpow_const (Or.inl h0)).comp_hasFDerivAt u hg

private lemma coe_units_inv3 {R : Type*} [CommRing R] (u : (Matrix (Fin 3) (Fin 3) R)ˣ) :
    Units.val u⁻¹ = (Units.val u)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).symm

private lemma spectrum_real_conj3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsUnit Q.det)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    spectrum ℝ (Q * M * Q⁻¹) = spectrum ℝ M := by
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  let u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := hQu.unit
  have hu : Units.val u = Q := rfl
  have hu_inv : Units.val u⁻¹ = Q⁻¹ := coe_units_inv3 u
  rw [← hu_inv, ← hu]
  exact spectrum.units_conjugate (R := ℝ) (a := M) (u := u)

private lemma matrixSpectralRadius_conj3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsUnit Q.det) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixSpectralRadius (Q * M * Q⁻¹) = matrixSpectralRadius M := by
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  let u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := hQu.unit
  let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let uℂ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := Units.map (φ : Matrix (Fin 3) (Fin 3) ℝ →* _) u
  have hu : Units.val u = Q := rfl
  have hu_inv : Units.val u⁻¹ = Q⁻¹ := coe_units_inv3 u
  have hconj : (Q * M * Q⁻¹).map Complex.ofReal =
      Units.val uℂ * (M.map Complex.ofReal) * Units.val uℂ⁻¹ := by
    change φ (Q * M * Q⁻¹) = φ (Units.val u) * φ M * φ (Units.val u⁻¹)
    rw [hu, hu_inv, map_mul, map_mul]
  rw [matrixSpectralRadius_def, matrixSpectralRadius_def, hconj,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.units_conjugate]

private noncomputable def nsFrameInv (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let etot := u 2 / u 0
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -v
    | 1, 1 => 1
    | 2, 0 => v ^ 2 - etot
    | 2, 1 => -v
    | 2, 2 => 1
    | _, _ => 0

end Helpers

/-! ### Section 6.1: 1D Compressible Navier–Stokes Model and Entropy Symmetrization -/

section Section6_1

/-- Physical admissibility predicate for a 1D ideal-gas conservative state `u = ![ρ, j, E]`:
adiabatic index `γ > 1`, positive density `ρ > 0`, and positive pressure `P > 0`. -/
def IsPhysicalNSState (γ : ℝ) (u : Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u

lemma isPhysicalNSState_def (γ : ℝ) (u : Fin 3 → ℝ) :
    IsPhysicalNSState γ u = (1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u) := by rfl

@[simp, grind =]
lemma isPhysicalNSState_iff (γ : ℝ) (u : Fin 3 → ℝ) :
    IsPhysicalNSState γ u ↔ 1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u := by rfl

/-- Ideal-gas equation of state in terms of specific internal energy:
`P = (γ - 1) ρ e` whenever `ρ ≠ 0`. -/
theorem eulerPressure_eq_mul_internalEnergy (γ : ℝ) (u : Fin 3 → ℝ) (hρ : u 0 ≠ 0) :
    eulerPressure γ u = (γ - 1) * u 0 * eulerInternalEnergy u := by
  rw [eulerPressure_def, eulerInternalEnergy_def]
  field_simp [hρ]

/-- Specific internal energy `e` is strictly positive on every physically admissible state. -/
theorem IsPhysicalNSState.internalEnergy_pos {γ : ℝ} {u : Fin 3 → ℝ}
    (h : IsPhysicalNSState γ u) : 0 < eulerInternalEnergy u := by
  rw [isPhysicalNSState_iff] at h
  obtain ⟨hγ, hρ, hP⟩ := h
  rw [eulerPressure_eq_mul_internalEnergy γ u hρ.ne'] at hP
  have hγ1 : 0 < (γ - 1) * u 0 := mul_pos (sub_pos.mpr hγ) hρ
  exact (mul_pos_iff_of_pos_left hγ1).mp hP

/-- Adiabatic sound speed `c = √(γ P / ρ)` is strictly positive on every physically admissible
state. -/
theorem IsPhysicalNSState.soundSpeed_pos {γ : ℝ} {u : Fin 3 → ℝ}
    (h : IsPhysicalNSState γ u) : 0 < nsSoundSpeed γ u := by
  rw [isPhysicalNSState_iff] at h
  obtain ⟨hγ, hρ, hP⟩ := h
  rw [nsSoundSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hP) hρ)

/-- Squared adiabatic sound speed `c² = γ (γ - 1) e` on any physically admissible state. -/
theorem IsPhysicalNSState.soundSpeed_sq {γ : ℝ} {u : Fin 3 → ℝ}
    (h : IsPhysicalNSState γ u) :
    nsSoundSpeed γ u ^ 2 = γ * (γ - 1) * eulerInternalEnergy u := by
  rw [isPhysicalNSState_iff] at h
  obtain ⟨hγ, hρ, hP⟩ := h
  rw [nsSoundSpeed_def, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hP.le) hρ.le),
    eulerPressure_eq_mul_internalEnergy γ u hρ.ne']
  field_simp [hρ.ne']

/-- Prandtl number `Pr = μ γ R / (κ (γ - 1))` for an ideal gas with dynamic viscosity `μ`,
heat capacity ratio `γ`, specific gas constant `R_gas`, and thermal conductivity `κ`. -/
noncomputable def nsPrandtl (μ γ R_gas κ : ℝ) : ℝ :=
  μ * γ * R_gas / (κ * (γ - 1))

lemma nsPrandtl_def :
    nsPrandtl = fun μ γ R_gas κ ↦ μ * γ * R_gas / (κ * (γ - 1)) := by rfl

@[simp, grind =]
lemma nsPrandtl_apply (μ γ R_gas κ : ℝ) :
    nsPrandtl μ γ R_gas κ = μ * γ * R_gas / (κ * (γ - 1)) := by rfl

/-- Dimensionless Navier–Stokes Knudsen number `ε = μ / (a ℓ ρ_c)` associated with kinetic speed
`a`, characteristic length `ℓ`, and characteristic density `ρ_c`. -/
noncomputable def nsKnudsen (μ a ℓ ρ_c : ℝ) : ℝ :=
  μ / (a * ℓ * ρ_c)

lemma nsKnudsen_def : nsKnudsen = fun μ a ℓ ρ_c ↦ μ / (a * ℓ * ρ_c) := by rfl

@[simp, grind =]
lemma nsKnudsen_apply (μ a ℓ ρ_c : ℝ) : nsKnudsen μ a ℓ ρ_c = μ / (a * ℓ * ρ_c) := by rfl

/-- Unit lower-triangular conservative-to-internal frame matrix `Q(u)` whose columns are
`![1, v, E/ρ]`, `![0, 1, v]`, and `![0, 0, 1]` (`v = j/ρ`). -/
noncomputable def nsStateFrame (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let etot := u 2 / u 0
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => v
    | 1, 1 => 1
    | 2, 0 => etot
    | 2, 1 => v
    | 2, 2 => 1
    | _, _ => 0

lemma nsStateFrame_def (u : Fin 3 → ℝ) :
    nsStateFrame u =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 1, 0 => v
        | 1, 1 => 1
        | 2, 0 => etot
        | 2, 1 => v
        | 2, 2 => 1
        | _, _ => 0 := by rfl

@[simp, grind =]
lemma nsStateFrame_apply (u : Fin 3 → ℝ) (i j : Fin 3) :
    nsStateFrame u i j =
      let v := u 1 / u 0
      let etot := u 2 / u 0
      match i.1, j.1 with
      | 0, 0 => 1
      | 1, 0 => v
      | 1, 1 => 1
      | 2, 0 => etot
      | 2, 1 => v
      | 2, 2 => 1
      | _, _ => 0 := by rfl

private lemma nsStateFrame_mul_inv (u : Fin 3 → ℝ) :
    nsStateFrame u * nsFrameInv u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [nsStateFrame_apply, nsFrameInv, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    ring

/-- The conservative-to-internal frame `nsStateFrame u` has unit determinant. -/
theorem nsStateFrame_det (u : Fin 3 → ℝ) : (nsStateFrame u).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [nsStateFrame_apply]

private lemma nsStateFrame_inv_eq (u : Fin 3 → ℝ) : (nsStateFrame u)⁻¹ = nsFrameInv u :=
  Matrix.inv_eq_right_inv (nsStateFrame_mul_inv u)

/-- The 1D compressible Navier–Stokes diffusion matrix `nsDiffMatrix γ ν Pr u` is lower
triangular (`i < j → D i j = 0`). -/
theorem nsDiffMatrix_lowerTriangular (γ ν Pr : ℝ) (u : Fin 3 → ℝ) {i j : Fin 3} (hij : i < j) :
    nsDiffMatrix γ ν Pr u i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [nsDiffMatrix_apply]

/-- Diagonal entries `(0, 4 ν / 3, γ ν / Pr)` of `nsDiffMatrix γ ν Pr u`. -/
theorem nsDiffMatrix_diag (γ ν Pr : ℝ) (u : Fin 3 → ℝ) :
    nsDiffMatrix γ ν Pr u 0 0 = 0 ∧
      nsDiffMatrix γ ν Pr u 1 1 = 4 * ν / 3 ∧
      nsDiffMatrix γ ν Pr u 2 2 = γ * ν / Pr := by
  refine ⟨by simp [nsDiffMatrix_apply], ?_, ?_⟩
  · simp only [nsDiffMatrix_apply, Fin.val_one]; ring
  · simp only [nsDiffMatrix_apply, Fin.val_two]; ring

/-- Explicit diagonalization of `nsDiffMatrix γ ν Pr u` by the unit lower-triangular frame
`nsStateFrame u`: `D = Q * diag(0, 4 ν / 3, γ ν / Pr) * Q⁻¹` unconditionally for all parameters
(including both `4 / 3 ≠ γ / Pr` and the coalescent case `4 / 3 = γ / Pr`). -/
theorem nsDiffMatrix_eq_conj_diagonal (γ ν Pr : ℝ) (u : Fin 3 → ℝ) :
    nsDiffMatrix γ ν Pr u =
      nsStateFrame u * Matrix.diagonal ![0, 4 * ν / 3, γ * ν / Pr] * (nsStateFrame u)⁻¹ := by
  rw [nsStateFrame_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [nsDiffMatrix_apply, nsStateFrame_apply, nsFrameInv, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    ring

/-- Exact real spectrum `{0, 4 ν / 3, γ ν / Pr}` of `nsDiffMatrix γ ν Pr u`, with all eigenvalues
non-negative whenever `0 ≤ ν`, `0 ≤ γ`, and `0 ≤ Pr`. -/
theorem nsDiffMatrix_spectrum (γ ν Pr : ℝ) (u : Fin 3 → ℝ) :
    spectrum ℝ (nsDiffMatrix γ ν Pr u) = {0, 4 * ν / 3, γ * ν / Pr} ∧
      (0 ≤ ν → 0 ≤ γ → 0 ≤ Pr → ∀ μ ∈ spectrum ℝ (nsDiffMatrix γ ν Pr u), 0 ≤ μ) := by
  have hQ_det : IsUnit (nsStateFrame u).det := by rw [nsStateFrame_det]; exact isUnit_one
  have hspec : spectrum ℝ (nsDiffMatrix γ ν Pr u) = {0, 4 * ν / 3, γ * ν / Pr} := by
    rw [nsDiffMatrix_eq_conj_diagonal, spectrum_real_conj3 hQ_det, spectrum_diagonal, range_vec3]
  refine ⟨hspec, fun hν hγ hPr μ hμ ↦ ?_⟩
  rw [hspec] at hμ
  rcases hμ with rfl | rfl | rfl <;> positivity

private lemma hasFDerivAt_eulerVelocity {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 1 / w 0)
      (rowCLM ((1 / u 0) • ![-(u 1 / u 0), 1, 0])) u := by
  convert hasFDerivAt_div_rowCLM (hasFDerivAt_coord1 u) (hasFDerivAt_coord0 u) hρ using 2
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_eq_mul] <;> field_simp [hρ] <;> ring

private lemma hasFDerivAt_eulerPressure (γ : ℝ) {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0) :
    let v := u 1 / u 0
    HasFDerivAt (eulerPressure γ)
      (rowCLM ![((γ - 1) / 2) * v ^ 2, -(γ - 1) * v, γ - 1]) u := by
  intro v
  have h1sq := hasFDerivAt_mul_rowCLM (hasFDerivAt_coord1 u) (hasFDerivAt_coord1 u)
  have h2u0 := hasFDerivAt_const_mul_rowCLM 2 (hasFDerivAt_coord0 u)
  have hdiv := hasFDerivAt_div_rowCLM h1sq h2u0 (mul_ne_zero two_ne_zero hρ)
  have hP := hasFDerivAt_const_mul_rowCLM (γ - 1)
    (hasFDerivAt_sub_rowCLM (hasFDerivAt_coord2 u) hdiv)
  have heq : eulerPressure γ = fun w : Fin 3 → ℝ ↦ (γ - 1) * (w 2 - (w 1 * w 1) / (2 * w 0)) := by
    ext w; rw [eulerPressure_def]; ring
  rw [heq]
  convert hP using 2
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [v, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] <;> field_simp [hρ] <;> ring

private lemma hasFDerivAt_eulerInternalEnergy {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0) :
    let v := u 1 / u 0
    let e := eulerInternalEnergy u
    HasFDerivAt eulerInternalEnergy
      (rowCLM ((1 / u 0) • ![v ^ 2 / 2 - e, -v, 1])) u := by
  intro v e
  have hetot := hasFDerivAt_div_rowCLM (hasFDerivAt_coord2 u) (hasFDerivAt_coord0 u) hρ
  have hv := hasFDerivAt_eulerVelocity hρ
  have hvsq := hasFDerivAt_mul_rowCLM hv hv
  have hsub := hasFDerivAt_sub_rowCLM hetot (hasFDerivAt_const_mul_rowCLM (1 / 2 : ℝ) hvsq)
  have heq : eulerInternalEnergy =
      fun w : Fin 3 → ℝ ↦ w 2 / w 0 - (1 / 2 : ℝ) * ((w 1 / w 0) * (w 1 / w 0)) := by
    ext w; rw [eulerInternalEnergy_def]; ring
  rw [heq]
  convert hsub using 2
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [v, e, eulerInternalEnergy_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] <;>
    field_simp [hρ] <;> ring

/-- Exact Fréchet derivative link for the 1D compressible Euler flux: whenever `u 0 ≠ 0`,
`eulerFluxJacobian γ u` is the Fréchet derivative of `eulerFlux γ` at `u`. -/
theorem hasFDerivAt_eulerFlux (γ : ℝ) {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (eulerFlux γ) (eulerFluxJacobian γ u).mulVecLin.toContinuousLinearMap u := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  rw [proj_comp_mulVecLin]
  have hP := hasFDerivAt_eulerPressure γ hρ
  have hv := hasFDerivAt_eulerVelocity hρ
  fin_cases i
  · change HasFDerivAt (fun x ↦ eulerFlux γ x 0) (rowCLM (eulerFluxJacobian γ u 0)) u
    simp only [eulerFlux_zero]
    convert hasFDerivAt_coord1 u using 2
    exact (fin3_eq_iff _ _).mpr ⟨rfl, rfl, rfl⟩
  · change HasFDerivAt (fun x ↦ eulerFlux γ x 1) (rowCLM (eulerFluxJacobian γ u 1)) u
    simp only [eulerFlux_one]
    have hmom := hasFDerivAt_add_rowCLM (hasFDerivAt_mul_rowCLM (hasFDerivAt_coord1 u) hv) hP
    have hfun : (fun w : Fin 3 → ℝ ↦ w 1 ^ 2 / w 0 + eulerPressure γ w) =
        fun w : Fin 3 → ℝ ↦ w 1 * (w 1 / w 0) + eulerPressure γ w := by
      ext w; ring
    rw [hfun]
    convert hmom using 2
    refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [eulerFluxJacobian_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply,
        Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul] <;> field_simp [hρ] <;> ring
  · change HasFDerivAt (fun x ↦ eulerFlux γ x 2) (rowCLM (eulerFluxJacobian γ u 2)) u
    simp only [eulerFlux_two]
    have hene := hasFDerivAt_mul_rowCLM (hasFDerivAt_add_rowCLM (hasFDerivAt_coord2 u) hP) hv
    have hfun : (fun w : Fin 3 → ℝ ↦ (w 2 + eulerPressure γ w) * w 1 / w 0) =
        fun w : Fin 3 → ℝ ↦ (w 2 + eulerPressure γ w) * (w 1 / w 0) := by
      ext w; ring
    rw [hfun]
    convert hene using 2
    refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [eulerFluxJacobian_apply, eulerPressure_def, Fin.val_zero, Fin.val_one,
        Fin.val_two, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_eq_mul] <;> field_simp [hρ] <;> ring

/-- Entropy variable `v = ∇_u η(u)` associated with the strictly convex physical entropy
`nsConvexEntropy γ u = -ρ log(P / ρ^γ)`. -/
noncomputable def nsEntropyVar (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ρ := u 0
  let v := u 1 / u 0
  let e := eulerInternalEnergy u
  ![-Real.log (eulerPressure γ u / ρ ^ γ) + γ - v ^ 2 / (2 * e), v / e, -1 / e]

lemma nsEntropyVar_def (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyVar γ u =
      let ρ := u 0
      let v := u 1 / u 0
      let e := eulerInternalEnergy u
      ![-Real.log (eulerPressure γ u / ρ ^ γ) + γ - v ^ 2 / (2 * e), v / e, -1 / e] := by rfl

@[simp, grind =]
lemma nsEntropyVar_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyVar γ u 0 =
      -Real.log (eulerPressure γ u / (u 0) ^ γ) + γ -
        (u 1 / u 0) ^ 2 / (2 * eulerInternalEnergy u) := by rfl

@[simp, grind =]
lemma nsEntropyVar_one (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyVar γ u 1 = (u 1 / u 0) / eulerInternalEnergy u := by rfl

@[simp, grind =]
lemma nsEntropyVar_two (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyVar γ u 2 = -1 / eulerInternalEnergy u := by rfl

private lemma hasFDerivAt_log_pressure_div_rpow {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) :
    let ρ := u 0
    let v := u 1 / u 0
    let e := eulerInternalEnergy u
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ Real.log (eulerPressure γ w / (w 0) ^ γ))
      (rowCLM ((1 / e) • ((1 / ρ) • ![v ^ 2 / 2 - e, -v, 1]) -
        ((γ - 1) / ρ) • ![1, 0, 0])) u := by
  intro ρ v e
  have he_pos := hu.internalEnergy_pos
  rw [isPhysicalNSState_iff] at hu
  obtain ⟨hγ, hρ, hP⟩ := hu
  have hP_eq := eulerPressure_eq_mul_internalEnergy γ u hρ.ne'
  have hrpow_pos : 0 < (u 0) ^ γ := Real.rpow_pos_of_pos hρ γ
  have hquot_ne : eulerPressure γ u / (u 0) ^ γ ≠ 0 := (div_pos hP hrpow_pos).ne'
  have hP_fd := hasFDerivAt_eulerPressure γ hρ.ne'
  have hrpow_fd := hasFDerivAt_rpow_rowCLM γ (hasFDerivAt_coord0 u) hρ.ne'
  have hdiv_fd := hasFDerivAt_div_rowCLM hP_fd hrpow_fd hrpow_pos.ne'
  have hlog_fd := hasFDerivAt_log_rowCLM hdiv_fd hquot_ne
  have hrpow_sub : (u 0) ^ (γ - 1) * u 0 = (u 0) ^ γ := by
    rw [← Real.rpow_add_one hρ.ne' (γ - 1)]; ring_nf
  have hrpow_eq : (u 0) ^ (γ - 1) = (u 0) ^ γ / u 0 := by
    rw [← hrpow_sub]; field_simp [hρ.ne']
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  convert hlog_fd using 2
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · simp only [ρ, v, e, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [hP_eq, hrpow_eq]
    field_simp [hγ1, hρ.ne', he_pos.ne', hrpow_pos.ne']
    ring
  · simp [ρ, v, e, hP_eq]
    field_simp [hγ1, hρ.ne', he_pos.ne', hrpow_pos.ne']
    ring
  · simp only [ρ, v, e, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val,
      smul_eq_mul, mul_zero, sub_zero]
    rw [hP_eq]
    field_simp [hγ1, hρ.ne', he_pos.ne', hrpow_pos.ne']

/-- Exact Fréchet derivative of `nsConvexEntropy γ` on physically admissible states: its gradient
is `nsEntropyVar γ u` (`fderiv ℝ (nsConvexEntropy γ) u h = nsEntropyVar γ u ⬝ᵥ h`). -/
theorem hasFDerivAt_nsConvexEntropy {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    HasFDerivAt (nsConvexEntropy γ)
      (∑ j : Fin 3, nsEntropyVar γ u j •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j) u := by
  change HasFDerivAt (nsConvexEntropy γ) (rowCLM (nsEntropyVar γ u)) u
  have he_pos := hu.internalEnergy_pos
  have hρ_pos : 0 < u 0 := (isPhysicalNSState_iff γ u |>.mp hu).2.1
  have hlog := hasFDerivAt_log_pressure_div_rpow hu
  have hneg_u0 := hasFDerivAt_neg_rowCLM (hasFDerivAt_coord0 u)
  have hfun : nsConvexEntropy γ =
      fun w : Fin 3 → ℝ ↦ (-w 0) * Real.log (eulerPressure γ w / (w 0) ^ γ) := by
    ext w; exact nsConvexEntropy_def γ w
  rw [hfun]
  convert hasFDerivAt_mul_rowCLM hneg_u0 hlog using 2
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [nsEntropyVar_zero, nsEntropyVar_one, nsEntropyVar_two, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] <;>
    field_simp [hρ_pos.ne', he_pos.ne'] <;> ring

/-- Exact second Fréchet derivative / Hessian link: on every physically admissible state `u`,
`nsEntropyHessian γ u` is the Fréchet derivative of the entropy gradient `nsEntropyVar γ` at
`u`. -/
theorem hasFDerivAt_nsEntropyVar {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    HasFDerivAt (nsEntropyVar γ) (nsEntropyHessian γ u).mulVecLin.toContinuousLinearMap u := by
  have he_pos := hu.internalEnergy_pos
  have hρ_pos : 0 < u 0 := (isPhysicalNSState_iff γ u |>.mp hu).2.1
  have hv := hasFDerivAt_eulerVelocity hρ_pos.ne'
  have he := hasFDerivAt_eulerInternalEnergy hρ_pos.ne'
  have hlog := hasFDerivAt_log_pressure_div_rpow hu
  have hv_div_e := hasFDerivAt_div_rowCLM hv he he_pos.ne'
  refine hasFDerivAt_pi'' fun i ↦ ?_
  rw [proj_comp_mulVecLin]
  fin_cases i
  · change HasFDerivAt (fun x ↦ nsEntropyVar γ x 0) (rowCLM (nsEntropyHessian γ u 0)) u
    simp only [nsEntropyVar_zero]
    have hneg_log := (hasFDerivAt_neg_rowCLM hlog).add_const γ
    have hkin_half := hasFDerivAt_const_mul_rowCLM (1 / 2 : ℝ) (hasFDerivAt_mul_rowCLM hv hv_div_e)
    have htot := hasFDerivAt_sub_rowCLM hneg_log hkin_half
    have hfun : (fun w : Fin 3 → ℝ ↦ -Real.log (eulerPressure γ w / (w 0) ^ γ) + γ -
          (w 1 / w 0) ^ 2 / (2 * eulerInternalEnergy w)) =
        fun w : Fin 3 → ℝ ↦ (-Real.log (eulerPressure γ w / (w 0) ^ γ) + γ) -
          (1 / 2 : ℝ) * ((w 1 / w 0) * ((w 1 / w 0) / eulerInternalEnergy w)) := by
      ext w; ring
    rw [hfun]
    convert htot using 2
    refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [nsEntropyHessian_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, smul_eq_mul] <;> field_simp [hρ_pos.ne', he_pos.ne'] <;> ring
  · change HasFDerivAt (fun x ↦ nsEntropyVar γ x 1) (rowCLM (nsEntropyHessian γ u 1)) u
    simp only [nsEntropyVar_one]
    convert hv_div_e using 2
    refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [nsEntropyHessian_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul] <;> field_simp [hρ_pos.ne', he_pos.ne'] <;> ring
  · change HasFDerivAt (fun x ↦ nsEntropyVar γ x 2) (rowCLM (nsEntropyHessian γ u 2)) u
    simp only [nsEntropyVar_two]
    have hneg_inv := hasFDerivAt_neg_rowCLM (hasFDerivAt_inv_rowCLM he he_pos.ne')
    have hfun : (fun w : Fin 3 → ℝ ↦ -1 / eulerInternalEnergy w) =
        fun w : Fin 3 → ℝ ↦ -(eulerInternalEnergy w)⁻¹ := by
      ext w; ring
    rw [hfun]
    convert hneg_inv using 2
    refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
      simp only [nsEntropyHessian_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul] <;> field_simp [hρ_pos.ne', he_pos.ne'] <;> ring

private noncomputable def nsCholeskyL (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let e := eulerInternalEnergy u
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -v
    | 1, 1 => 1
    | 2, 0 => v ^ 2 / 2 - e
    | 2, 1 => -v
    | 2, 2 => 1
    | _, _ => 0

private noncomputable def nsCholeskyLInv (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := u 1 / u 0
  let e := eulerInternalEnergy u
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => v
    | 1, 1 => 1
    | 2, 0 => v ^ 2 / 2 + e
    | 2, 1 => v
    | 2, 2 => 1
    | _, _ => 0

private lemma nsCholeskyL_det (u : Fin 3 → ℝ) : (nsCholeskyL u).det = 1 := by
  rw [Matrix.det_fin_three]; simp [nsCholeskyL]

private lemma nsCholeskyL_mul_inv (u : Fin 3 → ℝ) :
    nsCholeskyL u * nsCholeskyLInv u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [nsCholeskyL, nsCholeskyLInv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    ring

private lemma nsCholeskyLInv_eq_nsStateFrame (u : Fin 3 → ℝ) :
    nsCholeskyLInv u = nsStateFrame u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [nsCholeskyLInv, nsStateFrame_apply, eulerInternalEnergy_def, Matrix.of_apply]
  ring

private lemma nsEntropyHessian_eq_cholesky (γ : ℝ) (u : Fin 3 → ℝ) :
    let ρ := u 0
    let e := eulerInternalEnergy u
    nsEntropyHessian γ u =
      (nsCholeskyL u)ᵀ *
        Matrix.diagonal ![(γ - 1) / ρ, 1 / (ρ * e), 1 / (ρ * e ^ 2)] * nsCholeskyL u := by
  intro ρ e
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [ρ, e, nsEntropyHessian_def, nsCholeskyL, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    ring

/-- Strict convexity / positive definiteness of `nsEntropyHessian γ u` on every physically
admissible state `u`. -/
theorem nsEntropyHessian_posDef {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    (nsEntropyHessian γ u).PosDef := by
  have he := hu.internalEnergy_pos
  rw [isPhysicalNSState_iff] at hu
  obtain ⟨hγ, hρ, _⟩ := hu
  have hL_unit : IsUnit (nsCholeskyL u) := by
    rw [Matrix.isUnit_iff_isUnit_det, nsCholeskyL_det]; exact isUnit_one
  have hfact := nsEntropyHessian_eq_cholesky γ u
  have hstar : (nsCholeskyL u)ᵀ = star (nsCholeskyL u) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hfact, hstar, Matrix.IsUnit.posDef_star_left_conjugate_iff hL_unit,
    Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact div_pos (sub_pos.mpr hγ) hρ
  · exact div_pos one_pos (mul_pos hρ he)
  · exact div_pos one_pos (mul_pos hρ (pow_pos he 2))

/-- Entropy symmetrization of the 1D compressible Euler flux Jacobian:
`nsEntropyHessian γ u * eulerFluxJacobian γ u` is symmetric on every physically admissible state. -/
theorem nsEntropyHessian_mul_eulerFluxJacobian_isSymm {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) :
    (nsEntropyHessian γ u * eulerFluxJacobian γ u).IsSymm := by
  have he := hu.internalEnergy_pos
  have hρ : 0 < u 0 := (isPhysicalNSState_iff γ u |>.mp hu).2.1
  have hu2 : u 2 / u 0 = eulerInternalEnergy u + (u 1 / u 0) ^ 2 / 2 := by
    rw [eulerInternalEnergy_def]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [nsEntropyHessian_def, eulerFluxJacobian_apply, hu2,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, smul_eq_mul] <;>
    field_simp [hρ.ne', he.ne'] <;>
    ring

/-- Explicit rank-1 sum-of-squares formula for `(nsEntropyHessian γ u)⁻¹` on any physically
admissible state `u`. -/
theorem nsEntropyHessian_inv {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    let ρ := u 0
    let v := u 1 / u 0
    let etot := u 2 / u 0
    let e := eulerInternalEnergy u
    (nsEntropyHessian γ u)⁻¹ =
      (ρ / (γ - 1)) • Matrix.vecMulVec ![1, v, etot] ![1, v, etot] +
        (ρ * e) • Matrix.vecMulVec ![0, 1, v] ![0, 1, v] +
        (ρ * e ^ 2) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1] := by
  intro ρ v etot e
  have he_pos := hu.internalEnergy_pos
  rw [isPhysicalNSState_iff] at hu
  obtain ⟨hγ, hρ, _⟩ := hu
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  set B := (ρ / (γ - 1)) • Matrix.vecMulVec ![1, v, etot] ![1, v, etot] +
    (ρ * e) • Matrix.vecMulVec ![0, 1, v] ![0, 1, v] +
    (ρ * e ^ 2) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]
  have hB : B = nsStateFrame u *
      Matrix.diagonal ![ρ / (γ - 1), ρ * e, ρ * e ^ 2] * (nsStateFrame u)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j
    all_goals
      simp only [B, ρ, v, etot, e, nsStateFrame_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, smul_eq_mul]
      ring
  apply Matrix.inv_eq_right_inv
  have hL_frame : nsCholeskyL u * nsStateFrame u = 1 := by
    rw [← nsCholeskyLInv_eq_nsStateFrame u]; exact nsCholeskyL_mul_inv u
  have hLT_frame : (nsCholeskyL u)ᵀ * (nsStateFrame u)ᵀ = 1 := by
    have h1 : nsStateFrame u * nsCholeskyL u = 1 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals
        simp only [nsStateFrame_apply, nsCholeskyL, eulerInternalEnergy_def, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.one_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
        field_simp [hρ.ne']; ring
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [nsEntropyHessian_eq_cholesky, hB]
  set d₁ : Fin 3 → ℝ := ![(γ - 1) / ρ, 1 / (ρ * e), 1 / (ρ * e ^ 2)]
  set d₂ : Fin 3 → ℝ := ![ρ / (γ - 1), ρ * e, ρ * e ^ 2]
  have hd : Matrix.diagonal d₁ * Matrix.diagonal d₂ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [d₁, d₂, ρ, e, Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hγ1, hρ.ne', he_pos.ne']
  calc (nsCholeskyL u)ᵀ * Matrix.diagonal d₁ * nsCholeskyL u *
        (nsStateFrame u * Matrix.diagonal d₂ * (nsStateFrame u)ᵀ)
      = (nsCholeskyL u)ᵀ * Matrix.diagonal d₁ * (nsCholeskyL u * nsStateFrame u) *
          Matrix.diagonal d₂ * (nsStateFrame u)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (nsCholeskyL u)ᵀ * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * (nsStateFrame u)ᵀ := by
          rw [hL_frame, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hd, Matrix.mul_one, hLT_frame]

/-- Exact rank-2 symmetric sum-of-squares decomposition of `nsDiffMatrix γ ν Pr u * A₀⁻¹` on
physically admissible states (`main6.tex:1518–1530`). -/
theorem nsDiffMatrix_mul_nsEntropyHessian_inv {γ : ℝ} (ν Pr : ℝ) {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) :
    let ρ := u 0
    let v := u 1 / u 0
    let e := eulerInternalEnergy u
    nsDiffMatrix γ ν Pr u * (nsEntropyHessian γ u)⁻¹ =
      (4 / 3 * ν * ρ * e) • Matrix.vecMulVec ![0, 1, v] ![0, 1, v] +
        (γ * ν / Pr * ρ * e ^ 2) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1] := by
  intro ρ v e
  rw [nsEntropyHessian_inv hu]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [ρ, v, e, nsDiffMatrix_apply, eulerInternalEnergy_def, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul]
    ring

/-- Positive semidefiniteness of `nsDiffMatrix γ ν Pr u * (nsEntropyHessian γ u)⁻¹` for all
`0 ≤ ν`, `0 < Pr`, and physically admissible states `u`. -/
theorem nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef {γ ν Pr : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr) :
    (nsDiffMatrix γ ν Pr u * (nsEntropyHessian γ u)⁻¹).PosSemidef := by
  have he := hu.internalEnergy_pos
  have hu' := hu
  rw [isPhysicalNSState_iff] at hu'
  obtain ⟨hγ, hρ, _⟩ := hu'
  rw [nsDiffMatrix_mul_nsEntropyHessian_inv ν Pr hu]
  set c₁ : ℝ := 4 / 3 * ν * u 0 * eulerInternalEnergy u
  set c₂ : ℝ := γ * ν / Pr * u 0 * eulerInternalEnergy u ^ 2
  set w₁ : Fin 3 → ℝ := ![0, 1, u 1 / u 0]
  set w₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by
    have hγ0 : 0 ≤ γ := by linarith
    positivity
  have hsymm : (c₁ • Matrix.vecMulVec w₁ w₁ + c₂ • Matrix.vecMulVec w₂ w₂).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  have hquad : star x ⬝ᵥ ((c₁ • Matrix.vecMulVec w₁ w₁ + c₂ • Matrix.vecMulVec w₂ w₂) *ᵥ x) =
      c₁ * (x ⬝ᵥ w₁) ^ 2 + c₂ * (x ⬝ᵥ w₂) ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  rw [hquad]
  positivity

/-- Entropy-symmetrization proof (`diffusionMatrix_spectrum_nonneg_and_diagonalizable` from
Section 2) that `nsDiffMatrix γ ν Pr u` is diagonalizable over `ℝ` with non-negative real
spectrum for all `IsPhysicalNSState γ u`, `0 ≤ ν`, and `0 < Pr` (including `4 / 3 = γ / Pr`). -/
theorem nsDiffMatrix_diagonalizable_via_entropy {γ ν Pr : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr) :
    (∃ (Q : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (d : Fin 3 → ℝ),
        (∀ i, 0 ≤ d i) ∧ nsDiffMatrix γ ν Pr u = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ (nsDiffMatrix γ ν Pr u), 0 ≤ μ) :=
  diffusionMatrix_spectrum_nonneg_and_diagonalizable (nsEntropyHessian_posDef hu)
    (nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef hu hν hPr)

private noncomputable def eulerEigenModal (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := nsSoundSpeed γ u
  let e := eulerInternalEnergy u
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => -c
    | 1, 1 => 0
    | 1, 2 => c
    | 2, 0 => (γ - 1) * e
    | 2, 1 => -e
    | 2, 2 => (γ - 1) * e
    | _, _ => 0

private lemma eulerEigenModal_det (γ : ℝ) (u : Fin 3 → ℝ) :
    (eulerEigenModal γ u).det = 2 * nsSoundSpeed γ u * γ * eulerInternalEnergy u := by
  rw [Matrix.det_fin_three]
  simp only [eulerEigenModal, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Explicit eigenvector matrix `Q = nsStateFrame u * eulerEigenModal γ u` diagonalizing
`eulerFluxJacobian γ u` into `diag(v - c, v, v + c)` on every physically admissible state. -/
theorem eulerFluxJacobian_diagonalization {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    let v := u 1 / u 0
    let c := nsSoundSpeed γ u
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit Q.det ∧
        eulerFluxJacobian γ u = Q * Matrix.diagonal ![v - c, v, v + c] * Q⁻¹ := by
  intro v c
  have he := hu.internalEnergy_pos
  have hc := hu.soundSpeed_pos
  have hcsq := hu.soundSpeed_sq
  have hcsq' : nsSoundSpeed γ u ^ 2 = γ * (γ - 1) * (u 2 / u 0 - (u 1 / u 0) ^ 2 / 2) := by
    rw [← eulerInternalEnergy_def]; exact hcsq
  rw [isPhysicalNSState_iff] at hu
  obtain ⟨hγ, hρ, _⟩ := hu
  set Q := nsStateFrame u * eulerEigenModal γ u
  have hQ_det_val : Q.det = 2 * c * γ * eulerInternalEnergy u := by
    rw [Matrix.det_mul, nsStateFrame_det, one_mul, eulerEigenModal_det]
  have hQ_det : IsUnit Q.det := by
    rw [isUnit_iff_ne_zero, hQ_det_val]
    have hγ0 : 0 < γ := by linarith
    positivity
  refine ⟨Q, hQ_det, ?_⟩
  have hmul : eulerFluxJacobian γ u * Q = Q * Matrix.diagonal ![v - c, v, v + c] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Q, v, c, eulerFluxJacobian_apply, nsStateFrame_apply, eulerEigenModal,
        eulerInternalEnergy_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte]
    · ring
    · ring
    · ring
    · linear_combination -hcsq'
    · ring
    · linear_combination -hcsq'
    · linear_combination -(u 1 / u 0) * hcsq'
    · ring
    · linear_combination -(u 1 / u 0) * hcsq'
  calc eulerFluxJacobian γ u = eulerFluxJacobian γ u * (Q * Q⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hQ_det, Matrix.mul_one]
    _ = Q * Matrix.diagonal ![v - c, v, v + c] * Q⁻¹ := by rw [← Matrix.mul_assoc, hmul]

/-- Exact real spectrum `{v - c, v, v + c}` of `eulerFluxJacobian γ u` on physically admissible
states. -/
theorem eulerFluxJacobian_spectrum {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    let v := u 1 / u 0
    let c := nsSoundSpeed γ u
    spectrum ℝ (eulerFluxJacobian γ u) = {v - c, v, v + c} := by
  intro v c
  obtain ⟨Q, hQ_det, hdiag⟩ := eulerFluxJacobian_diagonalization hu
  rw [hdiag, spectrum_real_conj3 hQ_det, spectrum_diagonal, range_vec3]

/-- Exact spectral radius `matrixSpectralRadius (eulerFluxJacobian γ u) = |v| + c` on physically
admissible states (`main6.tex:1533`). -/
theorem eulerFluxJacobian_spectralRadius {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    matrixSpectralRadius (eulerFluxJacobian γ u) = |u 1 / u 0| + nsSoundSpeed γ u := by
  obtain ⟨Q, hQ_det, hdiag⟩ := eulerFluxJacobian_diagonalization hu
  set v := u 1 / u 0
  set c := nsSoundSpeed γ u
  have hc : 0 < c := hu.soundSpeed_pos
  set d : Fin 3 → ℝ := ![v - c, v, v + c]
  rw [hdiag, matrixSpectralRadius_conj3 hQ_det, matrixSpectralRadius_def,
    spectralRadius_eq_of_unital]
  have hmap : (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, spectrum_diagonal]
  have hbound : ∀ i : Fin 3, |d i| ≤ |v| + c := by
    intro i; fin_cases i
    · change |v - c| ≤ |v| + c
      exact (abs_sub v c).trans (by rw [abs_of_pos hc])
    · change |v| ≤ |v| + c
      linarith
    · change |v + c| ≤ |v| + c
      exact (abs_add_le v c).trans (by rw [abs_of_pos hc])
  have hcoe : ∀ r : ℝ, (‖(r : ℂ)‖₊ : ENNReal) = ENNReal.ofReal |r| := fun r ↦ by
    rcases le_or_gt 0 r with hr | hr
    · rw [Complex.nnNorm_real, abs_of_nonneg hr, Real.nnNorm_of_nonneg hr,
        ENNReal.ofReal_eq_coe_nnreal hr]
    · have hnr : 0 ≤ -r := by linarith
      rw [Complex.nnNorm_real, abs_of_neg hr, ← nnNorm_neg, Real.nnNorm_of_nonneg hnr,
        ENNReal.ofReal_eq_coe_nnreal hnr]
  have hsup : (⨆ z ∈ Set.range (fun i : Fin 3 ↦ (d i : ℂ)), (‖z‖₊ : ENNReal)) =
      ENNReal.ofReal (|v| + c) := by
    refine le_antisymm (iSup₂_le fun z ⟨i, hi⟩ ↦ ?_) ?_
    · rw [← hi, hcoe]
      exact ENNReal.ofReal_le_ofReal (hbound i)
    · rcases le_or_gt 0 v with hv | hv
      · have h2 : |d 2| = |v| + c := by
          change |v + c| = |v| + c
          rw [abs_of_nonneg hv, abs_of_nonneg (by linarith)]
        rw [← h2, ← hcoe]
        exact le_iSup₂ (f := fun z (_ : z ∈ Set.range fun i : Fin 3 ↦ (d i : ℂ)) ↦
          (‖z‖₊ : ENNReal)) (d 2 : ℂ) ⟨2, rfl⟩
      · have h0 : |d 0| = |v| + c := by
          change |v - c| = |v| + c
          rw [abs_of_neg hv, abs_of_neg (by linarith)]
          ring
        rw [← h0, ← hcoe]
        exact le_iSup₂ (f := fun z (_ : z ∈ Set.range fun i : Fin 3 ↦ (d i : ℂ)) ↦
          (‖z‖₊ : ENNReal)) (d 0 : ℂ) ⟨0, rfl⟩
  rw [hsup, ENNReal.toReal_ofReal (by positivity)]

/-- Joint intended-domain instantiation of Section 3's two-wave monotonicity, Proposition 1,
Corollary 1, and Corollary 2 on the 1D compressible Navier–Stokes system under the physical
subcharacteristic condition `|j / ρ| + c < a` (`main6.tex:1531–1539`). -/
theorem ns_twoWave_collision_wellPosed {γ ν Pr a : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) :
    let A₀ := nsEntropyHessian γ u
    let J := eulerFluxJacobian γ u
    let D := nsDiffMatrix γ ν Pr u
    let M' := twoWaveMaxwellianBlock J a
    let speeds : Fin 2 → ℝ := ![-a, a]
    let m₂' := ∑ i : Fin 2, speeds i ^ 2 • M' i
    let T := D * (m₂' - J ^ 2)⁻¹
    (∀ i : Fin 2, (A₀ * M' i).PosDef) ∧
      (A₀ * (m₂' - J ^ 2)).PosDef ∧
      IsUnit (m₂' - J ^ 2).det ∧
      (∀ μ ∈ spectrum ℝ (m₂' - J ^ 2), 0 < μ) ∧
      (∃ (Q : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (d : Fin 3 → ℝ),
        (∀ i, 0 ≤ d i) ∧ T = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ T, 0 ≤ μ) := by
  intro A₀ J D M' speeds m₂' T
  have hc_pos : 0 < nsSoundSpeed γ u := hu.soundSpeed_pos
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha.le
  have hA₀ : A₀.PosDef := nsEntropyHessian_posDef hu
  have hAJ : (A₀ * J).IsSymm := nsEntropyHessian_mul_eulerFluxJacobian_isSymm hu
  have hDA₀ : (D * A₀⁻¹).PosSemidef := nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef hu hν hPr
  have hrad : matrixSpectralRadius J < a := by rwa [eulerFluxJacobian_spectralRadius hu]
  have hM'_mono : ∀ i : Fin 2, (A₀ * M' i).PosDef :=
    (twoWaveMaxwellianBlock_monotone_iff ha_pos hA₀ hAJ).mpr hrad
  have hsum : ∑ i : Fin 2, M' i = 1 := by
    ext r s
    simp only [M', Fin.sum_univ_two, twoWaveMaxwellianBlock_zero, twoWaveMaxwellianBlock_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ |speeds i|) = a := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · have h1 := Finset.inf'_le (fun i : Fin 2 ↦ |speeds i|) (Finset.mem_univ 1)
      simp [speeds, abs_of_pos ha_pos] at h1 ⊢
    · fin_cases i <;> simp [speeds, abs_of_pos ha_pos]
  have hsub : matrixSpectralRadius J <
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ |speeds i|) := by
    rwa [hinf]
  have hK := collision_posDef_of_monotone_subcharacteristic hA₀ hAJ hM'_mono hsum hsub
  obtain ⟨hm₂_det, hm₂_spec⟩ :=
    subcharacteristic_diffusivity_isUnit_and_spectrum_pos hA₀ hAJ hM'_mono hsum hsub
  obtain ⟨_, _, _, _, hT_diag, hT_spec, _⟩ :=
    inv_collisionMatrix_similarity_and_spectrum hA₀ hAJ hM'_mono hsum hsub hDA₀
  exact ⟨hM'_mono, hK, hm₂_det, hm₂_spec, hT_diag, hT_spec⟩

/-- Physical entropy flux `g(u) = (j / ρ) η(u)` for the 1D compressible Navier–Stokes system,
satisfying `(∇_u g)ᵀ = (∇_u η)ᵀ f'(u)` on `IsPhysicalNSState γ u`. -/
noncomputable def nsEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (u 1 / u 0) * nsConvexEntropy γ u

lemma nsEntropyFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyFlux γ u = (u 1 / u 0) * nsConvexEntropy γ u := by rfl

@[simp, grind =]
lemma nsEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    nsEntropyFlux γ u = (u 1 / u 0) * nsConvexEntropy γ u := by rfl

/-- Exact Fréchet-derivative flux compatibility for `nsEntropyFlux γ`: on every physically
admissible state `u`, `(∇_u g) h = (∇_u η)ᵀ (f'(u) h)`. -/
theorem hasFDerivAt_nsEntropyFlux {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalNSState γ u) :
    HasFDerivAt (nsEntropyFlux γ)
      (∑ j : Fin 3, (∑ i : Fin 3, nsEntropyVar γ u i * eulerFluxJacobian γ u i j) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j) u := by
  change HasFDerivAt (nsEntropyFlux γ)
    (rowCLM (fun j ↦ ∑ i : Fin 3, nsEntropyVar γ u i * eulerFluxJacobian γ u i j)) u
  have he_pos := hu.internalEnergy_pos
  have hρ_pos : 0 < u 0 := (isPhysicalNSState_iff γ u |>.mp hu).2.1
  have he_ne : u 2 / u 0 - (u 1 / u 0) ^ 2 / 2 ≠ 0 := by
    rw [← eulerInternalEnergy_def]; exact he_pos.ne'
  have hv := hasFDerivAt_eulerVelocity hρ_pos.ne'
  have hη : HasFDerivAt (nsConvexEntropy γ) (rowCLM (nsEntropyVar γ u)) u :=
    hasFDerivAt_nsConvexEntropy hu
  have hfun : nsEntropyFlux γ = fun w : Fin 3 → ℝ ↦ (w 1 / w 0) * nsConvexEntropy γ w := by
    ext w; exact nsEntropyFlux_apply γ w
  rw [hfun]
  convert hasFDerivAt_mul_rowCLM hv hη using 2
  set L : ℝ := Real.log (eulerPressure γ u / (u 0) ^ γ)
  have hL : Real.log (eulerPressure γ u / (u 0) ^ γ) = L := rfl
  have hden1 : u 0 * u 2 * 2 - u 1 ^ 2 ≠ 0 := by
    intro h0; apply he_ne
    have hEq : u 2 / u 0 - (u 1 / u 0) ^ 2 / 2 = (u 0 * u 2 * 2 - u 1 ^ 2) / (2 * u 0 ^ 2) := by
      field_simp [hρ_pos.ne']
    rw [hEq, h0, zero_div]
  have hden2 : -u 1 ^ 2 + u 0 * u 2 * 2 ≠ 0 := fun h ↦ hden1 (by linarith)
  have hden3 : u 0 * 2 * u 2 - u 1 ^ 2 ≠ 0 := fun h ↦ hden1 (by linarith)
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_three, nsConvexEntropy_def, hL, nsEntropyVar_zero, nsEntropyVar_one,
      nsEntropyVar_two, eulerFluxJacobian_apply, eulerInternalEnergy_def, Pi.add_apply,
      Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul] <;>
    field_simp [hρ_pos.ne', he_ne, hden1, hden2, hden3] <;>
    field_simp [hρ_pos.ne', he_ne, hden1, hden2, hden3] <;>
    ring

private lemma differentiableAt_nsDiffMatrix (γ ν Pr : ℝ) {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0) :
    DifferentiableAt ℝ (nsDiffMatrix γ ν Pr) u := by
  have hv : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1 / w 0) u :=
    (hasFDerivAt_eulerVelocity hρ).differentiableAt
  have hetot : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 2 / w 0) u :=
    (hasFDerivAt_div_rowCLM (hasFDerivAt_coord2 u) (hasFDerivAt_coord0 u) hρ).differentiableAt
  have h21b : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ γ * (w 1 / w 0) / Pr) u := by
    rw [show (fun w : Fin 3 → ℝ ↦ γ * (w 1 / w 0) / Pr) =
        fun w ↦ (γ * (w 1 / w 0)) * Pr⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact (hv.const_mul γ).mul_const Pr⁻¹
  change DifferentiableAt ℝ (fun w (i j : Fin 3) ↦ nsDiffMatrix γ ν Pr w i j) u
  rw [differentiableAt_pi]; intro i
  rw [differentiableAt_pi]; intro j
  fin_cases i <;> fin_cases j <;> simp only [nsDiffMatrix_apply]
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact ((hv.const_mul (-(4 / 3 : ℝ))).const_mul ν)
  · exact differentiableAt_const (ν * (4 / 3 : ℝ))
  · exact differentiableAt_const 0
  · exact (((((hv.pow 2).const_mul (-(4 / 3 : ℝ))).add
      (((hv.pow 2).sub hetot).const_mul (γ / Pr)))).const_mul ν)
  · exact ((hv.const_mul (4 / 3 : ℝ)).sub h21b).const_mul ν
  · exact differentiableAt_const (ν * (γ / Pr))

/-- Intended-domain instantiation of `clausius_duhem_inequality` (Section 2) on the 1D
compressible Navier–Stokes system over the physical entropy domain `S = {w | IsPhysicalNSState γ w}`
(`main6.tex:126–139, 1518–1530`). -/
theorem ns_clausius_duhem_inequality {γ ν Pr : ℝ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hν : 0 ≤ ν) (hPr : 0 < Pr) {u : ℝ → ℝ → Fin 3 → ℝ}
    (hu_mem : ∀ t ∈ I, ∀ x ∈ Ω, IsPhysicalNSState γ (u t x))
    (hu_t : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_x : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u t y) Ω)
    (hpde : ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ eulerFlux γ (u t y)) x =
        deriv (fun y ↦ nsDiffMatrix γ ν Pr (u t y) *ᵥ deriv (fun z ↦ u t z) y) x) :
    ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ nsConvexEntropy γ (u s x)) t +
        deriv (fun y ↦ nsEntropyFlux γ (u t y)) x -
        deriv (fun y ↦ nsEntropyVar γ (u t y) ⬝ᵥ
          (nsDiffMatrix γ ν Pr (u t y) *ᵥ deriv (fun z ↦ u t z) y)) x ≤ 0 :=
  clausius_duhem_inequality (S := {w : Fin 3 → ℝ | IsPhysicalNSState γ w}) hΩ hu_mem hu_t hu_x
    (fun w hw ↦
      (hasFDerivAt_eulerFlux γ ((isPhysicalNSState_iff γ w).mp hw).2.1.ne').differentiableAt)
    (fun w hw ↦ differentiableAt_nsDiffMatrix γ ν Pr ((isPhysicalNSState_iff γ w).mp hw).2.1.ne')
    (fun w hw ↦ (hasFDerivAt_nsConvexEntropy hw).differentiableAt)
    (fun w hw z ↦ by
      rw [(hasFDerivAt_nsConvexEntropy hw).fderiv]
      simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, dotProduct])
    (fun _ hw ↦ hasFDerivAt_nsEntropyVar hw)
    (fun w hw ↦ (hasFDerivAt_nsEntropyFlux hw).differentiableAt)
    (fun w hw z ↦ by
      rw [(hasFDerivAt_nsEntropyFlux hw).fderiv,
        (hasFDerivAt_eulerFlux γ ((isPhysicalNSState_iff γ w).mp hw).2.1.ne').fderiv]
      simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProduct, Matrix.mulVec,
        smul_eq_mul]
      ring)
    (fun _ hw ↦ nsEntropyHessian_posDef hw)
    (fun _ hw ↦ nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef hw hν hPr)
    hpde

/-- Two-wave inverse collision matrix `Ωinv = (ε ω)⁻¹ D (m₂' - J²)⁻¹` on the 1D compressible
Navier–Stokes model (`main6.tex:766–767, 1529`). -/
noncomputable def nsTwoWaveOmegaInv (γ ν Pr a ε ω : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let J := eulerFluxJacobian γ u
  let M' := twoWaveMaxwellianBlock J a
  let speeds : Fin 2 → ℝ := ![-a, a]
  let m₂' := ∑ i : Fin 2, speeds i ^ 2 • M' i
  (ε * ω)⁻¹ • (nsDiffMatrix γ ν Pr u * (m₂' - J ^ 2)⁻¹)

lemma nsTwoWaveOmegaInv_def (γ ν Pr a ε ω : ℝ) (u : Fin 3 → ℝ) :
    nsTwoWaveOmegaInv γ ν Pr a ε ω u =
      (ε * ω)⁻¹ • (nsDiffMatrix γ ν Pr u *
        ((∑ i : Fin 2, (![-a, a] : Fin 2 → ℝ) i ^ 2 •
          twoWaveMaxwellianBlock (eulerFluxJacobian γ u) a i) -
          (eulerFluxJacobian γ u) ^ 2)⁻¹) := by rfl

/-- Non-vacuous singular-`D` instantiation of `eps_inv_collisionMatrix_spectrum_nonneg`
(Corollary 2) on the 1D compressible Navier–Stokes system (`det D = 0`, `0 < ε`, `0 < ω`): without
assuming invertible `Ωtilde`, `ε • Ωinv` is diagonalizable over `ℝ` with non-negative spectrum. -/
theorem ns_eps_inv_collisionMatrix_spectrum_nonneg {γ ν Pr a ε ω : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) :
    let Ωinv := nsTwoWaveOmegaInv γ ν Pr a ε ω u
    (nsDiffMatrix γ ν Pr u).det = 0 ∧
      (∃ (Q : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (d : Fin 3 → ℝ),
        (∀ i, 0 ≤ d i) ∧ ε • Ωinv = Q * Matrix.diagonal d * Q⁻¹) ∧
      (∀ μ ∈ spectrum ℝ (ε • Ωinv), 0 ≤ μ) := by
  intro Ωinv
  set J := eulerFluxJacobian γ u
  set D := nsDiffMatrix γ ν Pr u
  set M' := twoWaveMaxwellianBlock J a
  set speeds : Fin 2 → ℝ := ![-a, a]
  set m₂' := ∑ i : Fin 2, speeds i ^ 2 • M' i
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity [hu.soundSpeed_pos]) ha.le
  have hA₀ : (nsEntropyHessian γ u).PosDef := nsEntropyHessian_posDef hu
  have hAJ : (nsEntropyHessian γ u * J).IsSymm := nsEntropyHessian_mul_eulerFluxJacobian_isSymm hu
  have hDA₀ : (D * (nsEntropyHessian γ u)⁻¹).PosSemidef :=
    nsDiffMatrix_mul_nsEntropyHessian_inv_posSemidef hu hν hPr
  have hrad : matrixSpectralRadius J < a := by rwa [eulerFluxJacobian_spectralRadius hu]
  have hM' : ∀ i : Fin 2, (nsEntropyHessian γ u * M' i).PosDef :=
    (twoWaveMaxwellianBlock_monotone_iff ha_pos hA₀ hAJ).mpr hrad
  have hsum : ∑ i : Fin 2, M' i = 1 := by
    ext r s; simp only [M', Fin.sum_univ_two, twoWaveMaxwellianBlock_zero,
      twoWaveMaxwellianBlock_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]; ring
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ |speeds i|) = a := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · have h1 := Finset.inf'_le (fun i : Fin 2 ↦ |speeds i|) (Finset.mem_univ 1)
      simp [speeds, abs_of_pos ha_pos] at h1 ⊢
    · fin_cases i <;> simp [speeds, abs_of_pos ha_pos]
  have hsub : matrixSpectralRadius J <
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ |speeds i|) := by rwa [hinf]
  have hT : (ε * ω) • Ωinv = D * (∑ i : Fin 2, speeds i ^ 2 • M' i - J ^ 2)⁻¹ := by
    dsimp only [Ωinv]; rw [nsTwoWaveOmegaInv_def, smul_smul, mul_inv_cancel₀ (mul_pos hε hω).ne',
      one_smul]
  obtain ⟨hdiag, hspec, _⟩ :=
    eps_inv_collisionMatrix_spectrum_nonneg hA₀ hAJ hM' hsum hsub hDA₀ hω hT
  exact ⟨nsDiffMatrix_det_zero γ ν Pr u, hdiag, hspec⟩

private lemma ns_omegaInv_diag {γ ν Pr a ε ω : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) :
    ∃ (Q : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (d : Fin 3 → ℝ),
      (∀ i, 0 ≤ d i) ∧ nsTwoWaveOmegaInv γ ν Pr a ε ω u = Q * Matrix.diagonal d * Q⁻¹ := by
  obtain ⟨_, _, _, _, ⟨Q, d, hd, hT_diag⟩, _⟩ := ns_twoWave_collision_wellPosed hu hν hPr ha
  have hω_pos : 0 ≤ (ε * ω)⁻¹ := inv_nonneg.mpr (mul_pos hε hω).le
  refine ⟨Q, (ε * ω)⁻¹ • d, fun i ↦ mul_nonneg hω_pos (hd i), ?_⟩
  rw [nsTwoWaveOmegaInv_def, hT_diag, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma ns_omegaInv_row_zero (γ ν Pr a ε ω : ℝ) (u : Fin 3 → ℝ)
    {s : ℕ} [NeZero s] (col : Fin s × (Fin 2 × Fin 3)) :
    stageBlockDiag (fun _ : Fin s ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u))
      (0, (0, 0)) col = 0 := by
  rw [nsTwoWaveOmegaInv_def, stageBlockDiag_def, Matrix.of_apply]
  split_ifs <;> simp [Matrix.smul_apply, Matrix.mul_apply, nsDiffMatrix_apply]

/-- Stage-matrix invertibility `(T̂ + Â).det ≠ 0` for `lobattoIIIC2` on the singular-`D` 1D
compressible Navier–Stokes inverse collision matrix `Ωinv = (ε ω)⁻¹ D (m₂' - J²)⁻¹`
(`main6.tex:766–767`). -/
theorem ns_lobattoIIIC2_stage_invertible {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt) :
    IsUnit (stageBlockDiag
        (fun _ : Fin 2 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u)) +
      stageCoeffMat lobattoIIIC2 dt 2 3).det := by
  obtain ⟨Q, d, hd, hdiag⟩ := ns_omegaInv_diag hu hν hPr ha hε hω
  exact lobattoIIIC2_add_stageCoeffMat_isUnit_of_diag_nonneg hdt hd hdiag

/-- Stage-matrix invertibility `(T̂ + Â).det ≠ 0` for `lobattoIIIC4` on 1D compressible
Navier–Stokes (`main6.tex:766–767`). -/
theorem ns_lobattoIIIC4_stage_invertible {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt) :
    IsUnit (stageBlockDiag
        (fun _ : Fin 3 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u)) +
      stageCoeffMat lobattoIIIC4 dt 2 3).det := by
  obtain ⟨Q, d, hd, hdiag⟩ := ns_omegaInv_diag hu hν hPr ha hε hω
  exact lobattoIIIC4_add_stageCoeffMat_isUnit_of_diag_nonneg hdt hd hdiag

/-- Stage-matrix invertibility `(T̂ + Â).det ≠ 0` for `lobattoIIIC6` on 1D compressible
Navier–Stokes (`main6.tex:766–767`). -/
theorem ns_lobattoIIIC6_stage_invertible {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt) :
    IsUnit (stageBlockDiag
        (fun _ : Fin 4 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u)) +
      stageCoeffMat lobattoIIIC6 dt 2 3).det := by
  obtain ⟨Q, d, hd, hdiag⟩ := ns_omegaInv_diag hu hν hPr ha hε hω
  exact lobattoIIIC6_add_stageCoeffMat_isUnit_of_diag_nonneg hdt hd hdiag

/-- Explicit `lobattoIIIC2` DeC linear-system solution on singular-`D` 1D compressible
Navier–Stokes (`main6.tex:763–767`). -/
theorem ns_lobattoIIIC2_dec_solve_via_inv {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt)
    (b₀ Fnext Mnext : Fin 2 × (Fin 2 × Fin 3) → ℝ) :
    let That := stageBlockDiag
      (fun _ : Fin 2 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u))
    let Ahat := stageCoeffMat lobattoIIIC2 dt 2 3
    (That + Ahat) *ᵥ Fnext = That *ᵥ b₀ + Ahat *ᵥ Mnext ↔
      Fnext = (That + Ahat)⁻¹ *ᵥ (That *ᵥ b₀ + Ahat *ᵥ Mnext) :=
  dec_solve_via_inv (ns_lobattoIIIC2_stage_invertible hu hν hPr ha hε hω hdt)

/-- Explicit `lobattoIIIC4` DeC linear-system solution on singular-`D` 1D compressible
Navier–Stokes (`main6.tex:763–767`). -/
theorem ns_lobattoIIIC4_dec_solve_via_inv {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt)
    (b₀ Fnext Mnext : Fin 3 × (Fin 2 × Fin 3) → ℝ) :
    let That := stageBlockDiag
      (fun _ : Fin 3 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u))
    let Ahat := stageCoeffMat lobattoIIIC4 dt 2 3
    (That + Ahat) *ᵥ Fnext = That *ᵥ b₀ + Ahat *ᵥ Mnext ↔
      Fnext = (That + Ahat)⁻¹ *ᵥ (That *ᵥ b₀ + Ahat *ᵥ Mnext) :=
  dec_solve_via_inv (ns_lobattoIIIC4_stage_invertible hu hν hPr ha hε hω hdt)

/-- Explicit `lobattoIIIC6` DeC linear-system solution on singular-`D` 1D compressible
Navier–Stokes (`main6.tex:763–767`). -/
theorem ns_lobattoIIIC6_dec_solve_via_inv {γ ν Pr a ε ω dt : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalNSState γ u) (hν : 0 ≤ ν) (hPr : 0 < Pr)
    (ha : |u 1 / u 0| + nsSoundSpeed γ u < a) (hε : 0 < ε) (hω : 0 < ω) (hdt : 0 < dt)
    (b₀ Fnext Mnext : Fin 4 × (Fin 2 × Fin 3) → ℝ) :
    let That := stageBlockDiag
      (fun _ : Fin 4 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u))
    let Ahat := stageCoeffMat lobattoIIIC6 dt 2 3
    (That + Ahat) *ᵥ Fnext = That *ᵥ b₀ + Ahat *ᵥ Mnext ↔
      Fnext = (That + Ahat)⁻¹ *ᵥ (That *ᵥ b₀ + Ahat *ᵥ Mnext) :=
  dec_solve_via_inv (ns_lobattoIIIC6_stage_invertible hu hν hPr ha hε hω hdt)

/-- Singularity `(T̂ + Â).det = 0` of `lobattoIIIA2` on 1D compressible Navier–Stokes due to
vanishing row `0` of both `nsDiffMatrix` and `lobattoIIIA2.matrix` (`main6.tex:766`). -/
theorem ns_lobattoIIIA2_stage_singular (γ ν Pr a ε ω dt : ℝ) (u : Fin 3 → ℝ) :
    (stageBlockDiag (fun _ : Fin 2 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u)) +
      stageCoeffMat lobattoIIIA2 dt 2 3).det = 0 :=
  lobattoIIIA2_add_stageCoeffMat_det_zero dt (ns_omegaInv_row_zero γ ν Pr a ε ω u)

/-- Singularity `(T̂ + Â).det = 0` of `lobattoIIIA4` on 1D compressible Navier–Stokes due to
vanishing row `0` of both `nsDiffMatrix` and `lobattoIIIA4.matrix` (`main6.tex:766`). -/
theorem ns_lobattoIIIA4_stage_singular (γ ν Pr a ε ω dt : ℝ) (u : Fin 3 → ℝ) :
    (stageBlockDiag (fun _ : Fin 3 ↦ blockCollisionMatrix 2 (nsTwoWaveOmegaInv γ ν Pr a ε ω u)) +
      stageCoeffMat lobattoIIIA4 dt 2 3).det = 0 :=
  lobattoIIIA4_add_stageCoeffMat_det_zero dt (ns_omegaInv_row_zero γ ν Pr a ε ω u)

end Section6_1

end Papers.arxiv_2310_08356
