module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07952.BasisProjection
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Cylindrical and Axisymmetric SWME System Matrices, Fluxes, and Reductions

Formalizes in Lean under standard Lean axioms Sections 2.2–3 of
`axisymmetric/HASWME.tex` (`arXiv:2302.07952v2`) for general
radial and angular expansion orders `(Nr, Nt)`:

1. **Variables, fluxes, and system matrices**: Coordinate indices (`idxH`, `idxVr`, `idxAlpha`,
   `idxVt`, `idxGamma`), conservative state vector `consVar`, radial and angular conservative
   fluxes (`fluxRadial`, `fluxTheta`), non-conservative coupling matrices (`nonconsMatQ`,
   `nonconsMatQTheta`), cylindrical geometrical forcing `forcingVecG`, viscous/slip source
   `sourceVecS`, analytical flux Jacobian `fluxJacobian`, full ASWME system matrix `aswmeMatrix`,
   and hyperbolic regularization `haswmeMatrix`.
2. **Galerkin consistency**: Evaluation of `fluxRadial`, `fluxTheta`, `nonconsMatQTheta`, and
   `forcingVecG` against the $\sigma$-coordinate Galerkin integrals (`galerkin_flux_*`,
   `galerkin_fluxTheta_*`, `galerkin_forcing_*`, `nonconsMatQTheta_mulVec_*`).
3. **Fréchet differentiation and axisymmetric reduction**: Exact Fréchet derivative
   `hasFDerivAt_fluxRadial` showing
   $\partial F_r / \partial V - Q_r = A_A^{(N_r, N_\theta)}$, upper-right block decoupling
   `aswmeMatrix_upperRight_zero`, and $\theta$-invariance reduction
   (`fderiv_theta_eq_zero_of_axisymmetric`, `cylindrical_system_reduces_of_axisymmetric`) from the
   full cylindrical system to the quasi-1D ASWME.
4. **Primitive-to-conservative transformation**: Primitive vector `primVec`, map `consVarOfVec`,
   Jacobian `primJacobian` and explicit inverse `primJacobianInv`, chain-rule derivative
   `fderiv_fluxRadial_comp_consVarOfVec`, and similarity relation
   `primJacobianInv_mul_aswmeMatrix_mul_primJacobian`.

## Main declarations

* `idxH`, `idxVr`, `idxAlpha`, `idxVt`, `idxGamma`, `consVar`, `consAlpha`, `consGamma`.
* `fluxRadial`, `fluxTheta`, `nonconsMatQ`, `nonconsMatQTheta`, `forcingVecG`, `sourceVecS`,
  `fluxJacobian`, `aswmeMatrix`, `haswmeMatrix`.
* `galerkin_flux_r0`, `galerkin_flux_t0`, `galerkin_flux_ri`, `galerkin_flux_ti`,
  `galerkin_fluxTheta_r0`, `galerkin_fluxTheta_t0`, `galerkin_fluxTheta_ri`,
  `galerkin_fluxTheta_ti`, `galerkin_forcing_h`, `galerkin_forcing_r0`, `galerkin_forcing_t0`,
  `galerkin_forcing_ri`, `galerkin_forcing_ti`, `nonconsMatQTheta_mulVec_idxAlpha`,
  `nonconsMatQTheta_mulVec_idxGamma`.
* `hasFDerivAt_fluxRadial`, `toMatrix_fderiv_fluxRadial_sub_nonconsMatQ`,
  `aswmeMatrix_upperRight_zero`, `fderiv_theta_eq_zero_of_axisymmetric`,
  `cylindrical_system_reduces_of_axisymmetric`, `cylindrical_aswme_reduces_of_axisymmetric`.
* `primVec`, `consVarOfVec`, `primJacobian`, `primJacobianInv`, `hasFDerivAt_consVarOfVec`,
  `primJacobian_mul_inv`, `inv_mul_primJacobian`, `fderiv_fluxRadial_comp_consVarOfVec`,
  `primJacobianInv_mul_aswmeMatrix_mul_primJacobian`.

## Source correspondence

* `axisymmetric/HASWME.tex` (Sections 2.2–2.3 and Section 3:
  moment balance equations and fluxes $F_r, F_\theta$ at lines 74–119, compact cylindrical system
  form (`systemFormCylindrical`) with $A_r, A_\theta, F_r, F_\theta, Q_r, Q_\theta, G(V), S(V)$ at
  lines 124–133, axisymmetric $\theta$-invariance reduction (`systemFormCylindricalReduced`) at
  lines 228–238, and hyperbolic regularization $A_{HA}$ (`systemFormHyperbolicAxisymmetric`) at
  lines 312–320).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open MeasureTheory Polynomial
open scoped BigOperators Matrix

private lemma iint {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable 0 1

-- ## 1. Conservative variables, fluxes, sources, and system matrices

/-- Index of water height `h` in `Fin (Nr + Nt + 3)`. -/
def idxH (Nr Nt : ℕ) : Fin (Nr + Nt + 3) := ⟨0, by omega⟩
lemma idxH_def (Nr Nt : ℕ) : idxH Nr Nt = ⟨0, by omega⟩ := rfl
@[grind =] lemma idxH_val (Nr Nt : ℕ) : (idxH Nr Nt).1 = 0 := rfl

/-- Index of mean radial momentum `h * v_{r,m}` in `Fin (Nr + Nt + 3)`. -/
def idxVr (Nr Nt : ℕ) : Fin (Nr + Nt + 3) := ⟨1, by omega⟩
lemma idxVr_def (Nr Nt : ℕ) : idxVr Nr Nt = ⟨1, by omega⟩ := rfl
@[grind =] lemma idxVr_val (Nr Nt : ℕ) : (idxVr Nr Nt).1 = 1 := rfl

/-- Index of radial moment `h * α_j` (`1 ≤ j ≤ Nr`) in `Fin (Nr + Nt + 3)`. -/
def idxAlpha (Nr Nt j : ℕ) (_hj1 : 1 ≤ j) (hjN : j ≤ Nr) : Fin (Nr + Nt + 3) := ⟨j + 1, by omega⟩
lemma idxAlpha_def (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nr) : idxAlpha Nr Nt j hj1 hjN =
  ⟨j + 1, by omega⟩ := rfl
@[grind =] lemma idxAlpha_val (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nr) :
  (idxAlpha Nr Nt j hj1 hjN).1 = j + 1 := rfl

/-- Index of mean angular momentum `h * v_{θ,m}` in `Fin (Nr + Nt + 3)`. -/
def idxVt (Nr Nt : ℕ) : Fin (Nr + Nt + 3) := ⟨Nr + 2, by omega⟩
lemma idxVt_def (Nr Nt : ℕ) : idxVt Nr Nt = ⟨Nr + 2, by omega⟩ := rfl
@[grind =] lemma idxVt_val (Nr Nt : ℕ) : (idxVt Nr Nt).1 = Nr + 2 := rfl

/-- Index of angular moment `h * γ_j` (`1 ≤ j ≤ Nt`) in `Fin (Nr + Nt + 3)`. -/
def idxGamma (Nr Nt j : ℕ) (_hj1 : 1 ≤ j) (hjN : j ≤ Nt) : Fin (Nr + Nt + 3) :=
  ⟨Nr + 2 + j, by omega⟩
lemma idxGamma_def (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nt) : idxGamma Nr Nt j hj1 hjN =
  ⟨Nr + 2 + j, by omega⟩ := rfl
@[grind =] lemma idxGamma_val (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nt) :
  (idxGamma Nr Nt j hj1 hjN).1 = Nr + 2 + j := rfl

/-- Conservative variable vector
$V = (h, h v_{r,m}, h\alpha_1, \dots, h\alpha_{N_r}, h v_{\theta,m},
h\gamma_1, \dots, h\gamma_{N_\theta})$. -/
def consVar (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Fin (Nr + Nt + 3) → ℝ := fun k ↦ if k.1 = 0 then h else if k.1 = 1 then h * vrm else if k.1 ≤
  Nr + 1 then h * α (k.1 - 1) else if k.1 = Nr + 2 then h * vθm else h * γ (k.1 - (Nr + 2))
lemma consVar_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) : consVar Nr Nt h
    vrm α vθm γ = fun k ↦ if k.1 = 0 then h else if k.1 = 1 then h * vrm else if k.1 ≤ Nr + 1
    then h * α (k.1 - 1) else if k.1 = Nr + 2 then h * vθm else h * γ (k.1 - (Nr + 2)) := rfl
@[grind =] lemma consVar_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (k : Fin (Nr + Nt + 3)) : consVar Nr Nt h vrm α vθm γ k = if k.1 = 0 then h else if k.1 = 1
    then h * vrm else if k.1 ≤ Nr + 1 then h * α (k.1 - 1) else if k.1 = Nr + 2 then h * vθm
    else h * γ (k.1 - (Nr + 2)) := rfl
@[simp] theorem consVar_idxH (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    consVar Nr Nt h vrm α vθm γ (idxH Nr Nt) = h := by simp [consVar_apply, idxH_val]
@[simp] theorem consVar_idxVr (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    consVar Nr Nt h vrm α vθm γ (idxVr Nr Nt) = h * vrm := by simp [consVar_apply, idxVr_val]
@[simp] theorem consVar_idxAlpha (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nr) (h vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) : consVar Nr Nt h vrm α vθm γ (idxAlpha Nr Nt j hj1 hjN) =
    h * α j := by
  rw [consVar_apply, idxAlpha_val]; split_ifs <;> first | contradiction | omega | simp
@[simp] theorem consVar_idxVt (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    consVar Nr Nt h vrm α vθm γ (idxVt Nr Nt) = h * vθm := by
  rw [consVar_apply, idxVt_val]; split_ifs <;> first | contradiction | omega | rfl
@[simp] theorem consVar_idxGamma (Nr Nt j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nt) (h vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) : consVar Nr Nt h vrm α vθm γ (idxGamma Nr Nt j hj1 hjN) =
    h * γ j := by rw [consVar_apply, idxGamma_val]; split_ifs <;> first | omega | simp

/-- Extraction of the `j`-th radial conservative moment $h \alpha_j$ (`1 ≤ j ≤ Nr`). -/
def consAlpha (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) (j : ℕ) : ℝ :=
  if _ : 1 ≤ j ∧ j ≤ Nr then V ⟨j + 1, by omega⟩ else 0
lemma consAlpha_def (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) : consAlpha Nr Nt V = fun j ↦
  if _ : 1 ≤ j ∧ j ≤ Nr then V ⟨j + 1, by omega⟩ else 0 := rfl
@[grind =] lemma consAlpha_apply (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) (j : ℕ) :
  consAlpha Nr Nt V j = if _ : 1 ≤ j ∧ j ≤ Nr then V ⟨j + 1, by omega⟩ else 0 := rfl

/-- Extraction of the `j`-th angular conservative moment $h \gamma_j$ (`1 ≤ j ≤ Nt`). -/
def consGamma (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) (j : ℕ) : ℝ :=
  if _ : 1 ≤ j ∧ j ≤ Nt then V ⟨Nr + 2 + j, by omega⟩ else 0
lemma consGamma_def (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) : consGamma Nr Nt V = fun j ↦
  if _ : 1 ≤ j ∧ j ≤ Nt then V ⟨Nr + 2 + j, by omega⟩ else 0 := rfl
@[grind =] lemma consGamma_apply (Nr Nt : ℕ) (V : Fin (Nr + Nt + 3) → ℝ) (j : ℕ) :
  consGamma Nr Nt V j = if _ : 1 ≤ j ∧ j ≤ Nt then V ⟨Nr + 2 + j, by omega⟩ else 0 := rfl

/-- Evaluation of `consAlpha` on a conservative state vector `consVar`. -/
theorem consAlpha_consVar (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (j : ℕ) :
    consAlpha Nr Nt (consVar Nr Nt h vrm α vθm γ) j = if 1 ≤ j ∧ j ≤ Nr then h * α j else 0 := by
  rw [consAlpha_apply]; split_ifs with hj
  · simpa [idxAlpha_def] using consVar_idxAlpha Nr Nt j hj.1 hj.2 h vrm α vθm γ
  · rfl

/-- Evaluation of `consGamma` on a conservative state vector `consVar`. -/
theorem consGamma_consVar (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (j : ℕ) :
    consGamma Nr Nt (consVar Nr Nt h vrm α vθm γ) j = if 1 ≤ j ∧ j ≤ Nt then h * γ j else 0 := by
  rw [consGamma_apply]; split_ifs with hj
  · simpa [idxGamma_def] using consVar_idxGamma Nr Nt j hj.1 hj.2 h vrm α vθm γ
  · rfl

/-- Radial conservative flux vector $F_r(V)$ for the $(N_r, N_\theta)$ axisymmetric SWME with
$e_z = 1$. -/
def fluxRadial (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ) : Fin (Nr + Nt + 3) → ℝ :=
  fun row ↦ let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt); let mt := V (idxVt Nr Nt)
    if row.1 = 0 then mr else if row.1 = 1 then mr ^ 2 / h + (∑ j ∈ Finset.Icc 1 Nr,
      (consAlpha Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h ^ 2
    else if row.1 ≤ Nr + 1 then 2 * mr * consAlpha Nr Nt V (row.1 - 1) / h + ∑ j ∈ Finset.Icc 1 Nr,
      ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * consAlpha Nr Nt V j * consAlpha Nr Nt V k / h
    else if row.1 = Nr + 2 then mr * mt / h + ∑ j ∈ Finset.Icc 1 (min Nr Nt), consAlpha Nr Nt V j
      * consGamma Nr Nt V j / ((2 * (j : ℝ) + 1) * h) else (mr * consGamma Nr Nt V (row.1 -
      (Nr + 2)) + mt * consAlpha Nr Nt V (row.1 - (Nr + 2))) / h + ∑ j ∈ Finset.Icc 1 Nr,
      ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j k * consAlpha Nr Nt V j *
        consGamma Nr Nt V k / h
lemma fluxRadial_def (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ) :
    fluxRadial Nr Nt g V = fun row ↦ let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt);
      let mt := V (idxVt Nr Nt); if row.1 = 0 then mr else if row.1 = 1 then mr ^ 2 / h +
        (∑ j ∈ Finset.Icc 1 Nr, (consAlpha Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h
        ^ 2 else if row.1 ≤ Nr + 1 then 2 * mr * consAlpha Nr Nt V (row.1 - 1) / h + ∑ j ∈
        Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * consAlpha Nr Nt V j *
        consAlpha Nr Nt V k / h else if row.1 = Nr + 2 then mr * mt / h +
        ∑ j ∈ Finset.Icc 1 (min Nr Nt), consAlpha Nr Nt V j * consGamma Nr Nt V j / ((2 * (j : ℝ)
        + 1) * h) else (mr * consGamma Nr Nt V (row.1 - (Nr + 2)) + mt * consAlpha Nr Nt V (row.1 -
        (Nr + 2))) / h + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j
        k * consAlpha Nr Nt V j * consGamma Nr Nt V k / h := rfl
@[grind =] lemma fluxRadial_apply (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ)
    (row : Fin (Nr + Nt + 3)) : fluxRadial Nr Nt g V row =
      let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt); let mt := V (idxVt Nr Nt)
      if row.1 = 0 then mr else if row.1 = 1 then mr ^ 2 / h + (∑ j ∈ Finset.Icc 1 Nr,
        (consAlpha Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h ^ 2
      else if row.1 ≤ Nr + 1 then 2 * mr * consAlpha Nr Nt V (row.1 - 1) / h + ∑ j ∈ Finset.Icc 1
        Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * consAlpha Nr Nt V j *
        consAlpha Nr Nt V k / h else if row.1 = Nr + 2 then mr * mt / h +
        ∑ j ∈ Finset.Icc 1 (min Nr Nt), consAlpha Nr Nt V j * consGamma Nr Nt V j / ((2 * (j : ℝ)
        + 1) * h) else (mr * consGamma Nr Nt V (row.1 - (Nr + 2)) + mt * consAlpha Nr Nt V (row.1 -
        (Nr + 2))) / h + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j
        k * consAlpha Nr Nt V j * consGamma Nr Nt V k / h := rfl

private lemma sum_div_h_sq {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u v : ℕ → ℝ)
    (huv : ∀ j ∈ Finset.Icc 1 N, u j = h * v j) :
    ∑ j ∈ Finset.Icc 1 N, (u j) ^ 2 / ((2 * (j : ℝ) + 1) * h) =
      h * ∑ j ∈ Finset.Icc 1 N, (v j) ^ 2 / (2 * (j : ℝ) + 1) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [huv j hj]; field_simp [hh]

private lemma sum_div_h_pair {N : ℕ} {h : ℝ} (hh : h ≠ 0) (u₁ u₂ v₁ v₂ : ℕ → ℝ)
    (h₁ : ∀ j ∈ Finset.Icc 1 N, u₁ j = h * v₁ j) (h₂ : ∀ j ∈ Finset.Icc 1 N, u₂ j = h * v₂ j) :
    ∑ j ∈ Finset.Icc 1 N, u₁ j * u₂ j / ((2 * (j : ℝ) + 1) * h) =
      h * ∑ j ∈ Finset.Icc 1 N, v₁ j * v₂ j / (2 * (j : ℝ) + 1) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h₁ j hj, h₂ j hj]; field_simp [hh]

private lemma sum2_coeffA_div_h {N₁ N₂ i : ℕ} {h : ℝ} (hh : h ≠ 0) (u₁ u₂ v₁ v₂ : ℕ → ℝ)
    (h₁ : ∀ j ∈ Finset.Icc 1 N₁, u₁ j = h * v₁ j)
    (h₂ : ∀ k ∈ Finset.Icc 1 N₂, u₂ k = h * v₂ k) :
    ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, coeffA i j k * u₁ j * u₂ k / h =
      h * ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, coeffA i j k * v₁ j * v₂ k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [h₁ j hj, h₂ k hk]; field_simp [hh]

private lemma consAlpha_mem {Nr Nt : ℕ} (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    {M : ℕ} (hM : M ≤ Nr) : ∀ j ∈ Finset.Icc 1 M,
      consAlpha Nr Nt (consVar Nr Nt h vrm α vθm γ) j = h * α j := fun j hj ↦ by
  have hj' := Finset.mem_Icc.mp hj
  rw [consAlpha_consVar, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hj'.1, hj'.2.trans hM⟩ hn)]

private lemma consGamma_mem {Nr Nt : ℕ} (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    {M : ℕ} (hM : M ≤ Nt) : ∀ j ∈ Finset.Icc 1 M,
      consGamma Nr Nt (consVar Nr Nt h vrm α vθm γ) j = h * γ j := fun j hj ↦ by
  have hj' := Finset.mem_Icc.mp hj
  rw [consGamma_consVar, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hj'.1, hj'.2.trans hM⟩ hn)]

/-- Mass-balance component of `fluxRadial` on `consVar`. -/
theorem fluxRadial_consVar_idxH (Nr Nt : ℕ) (g h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxH Nr Nt) = h * vrm := by
  simp [fluxRadial_apply, idxH_val]

/-- Mean radial momentum component of `fluxRadial` on `consVar` for `h ≠ 0`. -/
theorem fluxRadial_consVar_idxVr (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVr Nr Nt) =
      h * (vrm ^ 2 + ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1)) + g / 2 * h ^ 2 := by
  simp only [fluxRadial_apply, idxVr_val, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, consVar_idxH,
    consVar_idxVr]
  rw [sum_div_h_sq hh _ α (consAlpha_mem h vrm α vθm γ le_rfl)]; field_simp [hh]

/-- Radial moment `i` component of `fluxRadial` on `consVar` for `h ≠ 0`. -/
theorem fluxRadial_consVar_idxAlpha (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr)
    {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxAlpha Nr Nt i hi1 hiN) =
      h * (2 * vrm * α i + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr,
        coeffA i j k * α j * α k) := by
  simp only [fluxRadial_apply, idxAlpha_val, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
    show i + 1 ≤ Nr + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, consVar_idxH, consVar_idxVr]
  rw [consAlpha_consVar, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hi1, hiN⟩ hn),
    sum2_coeffA_div_h hh _ _ α α (consAlpha_mem h vrm α vθm γ le_rfl)
      (consAlpha_mem h vrm α vθm γ le_rfl)]; field_simp [hh]

/-- Mean angular momentum component of `fluxRadial` on `consVar` for `h ≠ 0`. -/
theorem fluxRadial_consVar_idxVt (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVt Nr Nt) =
      h * (vrm * vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1)) := by
  simp only [fluxRadial_apply, idxVt_val, show Nr + 2 ≠ 0 by omega, show Nr + 2 ≠ 1 by omega,
    show ¬(Nr + 2 ≤ Nr + 1) by omega, ↓reduceIte, consVar_idxH, consVar_idxVr, consVar_idxVt]
  rw [sum_div_h_pair hh _ _ α γ (consAlpha_mem h vrm α vθm γ (min_le_left _ _))
    (consGamma_mem h vrm α vθm γ (min_le_right _ _))]; field_simp [hh]

/-- Angular moment `i` component of `fluxRadial` on `consVar` for `h ≠ 0`. -/
theorem fluxRadial_consVar_idxGamma (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt)
    {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxGamma Nr Nt i hi1 hiN) =
      h * (vrm * γ i + (if i ≤ Nr then vθm * α i else 0) +
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k) := by
  simp only [fluxRadial_apply, idxGamma_val, show Nr + 2 + i ≠ 0 by omega,
    show Nr + 2 + i ≠ 1 by omega, show ¬(Nr + 2 + i ≤ Nr + 1) by omega,
    show Nr + 2 + i ≠ Nr + 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
    consVar_idxH, consVar_idxVr, consVar_idxVt]
  rw [consGamma_consVar, consAlpha_consVar, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hi1, hiN⟩ hn),
    sum2_coeffA_div_h hh _ _ α γ (consAlpha_mem h vrm α vθm γ le_rfl)
      (consGamma_mem h vrm α vθm γ le_rfl)]
  by_cases hiNr : i ≤ Nr <;> simp [hi1, hiNr] <;> field_simp [hh]

/-- Angular conservative flux vector
$F_\theta(V) = (h v_{\theta,m}, F_\theta^0, \dots, F_\theta^{N_r},
\tilde{F}_\theta^0, \dots, \tilde{F}_\theta^{N_\theta})$ with $e_z = 1$. -/
def fluxTheta (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ) : Fin (Nr + Nt + 3) → ℝ :=
  fun row ↦ let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt); let mt := V (idxVt Nr Nt)
    if row.1 = 0 then mt else if row.1 = 1 then mr * mt / h + ∑ j ∈ Finset.Icc 1 (min Nr Nt),
      consAlpha Nr Nt V j * consGamma Nr Nt V j / ((2 * (j : ℝ) + 1) * h)
    else if row.1 ≤ Nr + 1 then (mr * consGamma Nr Nt V (row.1 - 1) +
      mt * consAlpha Nr Nt V (row.1 - 1)) / h + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
      coeffA (row.1 - 1) j k * consAlpha Nr Nt V j * consGamma Nr Nt V k / h
    else if row.1 = Nr + 2 then mt ^ 2 / h + (∑ j ∈ Finset.Icc 1 Nt,
      (consGamma Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h ^ 2
    else 2 * mt * consGamma Nr Nt V (row.1 - (Nr + 2)) / h + ∑ j ∈ Finset.Icc 1 Nt,
      ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j k * consGamma Nr Nt V j *
        consGamma Nr Nt V k / h
lemma fluxTheta_def (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ) :
    fluxTheta Nr Nt g V = fun row ↦ let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt);
      let mt := V (idxVt Nr Nt); if row.1 = 0 then mt else if row.1 = 1 then mr * mt / h +
        ∑ j ∈ Finset.Icc 1 (min Nr Nt), consAlpha Nr Nt V j * consGamma Nr Nt V j /
          ((2 * (j : ℝ) + 1) * h)
      else if row.1 ≤ Nr + 1 then (mr * consGamma Nr Nt V (row.1 - 1) +
        mt * consAlpha Nr Nt V (row.1 - 1)) / h + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
        coeffA (row.1 - 1) j k * consAlpha Nr Nt V j * consGamma Nr Nt V k / h
      else if row.1 = Nr + 2 then mt ^ 2 / h + (∑ j ∈ Finset.Icc 1 Nt,
        (consGamma Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h ^ 2
      else 2 * mt * consGamma Nr Nt V (row.1 - (Nr + 2)) / h + ∑ j ∈ Finset.Icc 1 Nt,
        ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j k * consGamma Nr Nt V j *
          consGamma Nr Nt V k / h := rfl
@[grind =] lemma fluxTheta_apply (Nr Nt : ℕ) (g : ℝ) (V : Fin (Nr + Nt + 3) → ℝ)
    (row : Fin (Nr + Nt + 3)) : fluxTheta Nr Nt g V row =
      let h := V (idxH Nr Nt); let mr := V (idxVr Nr Nt); let mt := V (idxVt Nr Nt)
      if row.1 = 0 then mt else if row.1 = 1 then mr * mt / h + ∑ j ∈ Finset.Icc 1 (min Nr Nt),
        consAlpha Nr Nt V j * consGamma Nr Nt V j / ((2 * (j : ℝ) + 1) * h)
      else if row.1 ≤ Nr + 1 then (mr * consGamma Nr Nt V (row.1 - 1) +
        mt * consAlpha Nr Nt V (row.1 - 1)) / h + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
        coeffA (row.1 - 1) j k * consAlpha Nr Nt V j * consGamma Nr Nt V k / h
      else if row.1 = Nr + 2 then mt ^ 2 / h + (∑ j ∈ Finset.Icc 1 Nt,
        (consGamma Nr Nt V j) ^ 2 / ((2 * (j : ℝ) + 1) * h)) + g / 2 * h ^ 2
      else 2 * mt * consGamma Nr Nt V (row.1 - (Nr + 2)) / h + ∑ j ∈ Finset.Icc 1 Nt,
        ∑ k ∈ Finset.Icc 1 Nt, coeffA (row.1 - (Nr + 2)) j k * consGamma Nr Nt V j *
          consGamma Nr Nt V k / h := rfl

/-- Mass-balance component of `fluxTheta` on `consVar`. -/
theorem fluxTheta_consVar_idxH (Nr Nt : ℕ) (g h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    fluxTheta Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxH Nr Nt) = h * vθm := by
  simp [fluxTheta_apply, idxH_val]

/-- Non-conservative matrix $Q_r$ in the radial direction. -/
def nonconsMatQ (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  Matrix.of fun row col ↦ if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0
    else if row.1 ≤ Nr + 1 then if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then
      (if row.1 - 1 = col.1 - 1 then vrm else 0) -
        ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - 1) k * α k else 0
    else if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then (if row.1 - (Nr + 2) = col.1 - 1 then vθm else 0) -
      ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - 1) k * γ k else 0
lemma nonconsMatQ_def (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    nonconsMatQ Nr Nt vrm α vθm γ = Matrix.of fun row col ↦
      if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0 else if row.1 ≤ Nr + 1 then
        if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then (if row.1 - 1 = col.1 - 1 then vrm else 0) -
          ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - 1) k * α k else 0
      else if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then (if row.1 - (Nr + 2) = col.1 - 1 then vθm else 0) -
        ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - 1) k * γ k else 0 := rfl
@[grind =] lemma nonconsMatQ_apply (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin (Nr + Nt + 3)) : nonconsMatQ Nr Nt vrm α vθm γ row col =
      if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0 else if row.1 ≤ Nr + 1 then
        if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then (if row.1 - 1 = col.1 - 1 then vrm else 0) -
          ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - 1) k * α k else 0
      else if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then (if row.1 - (Nr + 2) = col.1 - 1 then vθm else 0) -
        ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - 1) k * γ k else 0 := rfl

/-- Non-conservative matrix $Q_\theta$ in the angular direction. -/
def nonconsMatQTheta (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  Matrix.of fun row col ↦ if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0
    else if row.1 ≤ Nr + 1 then if Nr + 3 ≤ col.1 then (if row.1 - 1 = col.1 - (Nr + 2) then vrm
      else 0) - ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - (Nr + 2)) k * α k else 0
    else if Nr + 3 ≤ col.1 then (if row.1 - (Nr + 2) = col.1 - (Nr + 2) then vθm else 0) -
      ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - (Nr + 2)) k * γ k else 0
lemma nonconsMatQTheta_def (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    nonconsMatQTheta Nr Nt vrm α vθm γ = Matrix.of fun row col ↦
      if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0 else if row.1 ≤ Nr + 1 then
        if Nr + 3 ≤ col.1 then (if row.1 - 1 = col.1 - (Nr + 2) then vrm else 0) -
          ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - (Nr + 2)) k * α k else 0
      else if Nr + 3 ≤ col.1 then (if row.1 - (Nr + 2) = col.1 - (Nr + 2) then vθm else 0) -
        ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - (Nr + 2)) k * γ k else 0 := rfl
@[grind =] lemma nonconsMatQTheta_apply (Nr Nt : ℕ) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin (Nr + Nt + 3)) : nonconsMatQTheta Nr Nt vrm α vθm γ row col =
      if row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2 then 0 else if row.1 ≤ Nr + 1 then
        if Nr + 3 ≤ col.1 then (if row.1 - 1 = col.1 - (Nr + 2) then vrm else 0) -
          ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - (Nr + 2)) k * α k else 0
      else if Nr + 3 ≤ col.1 then (if row.1 - (Nr + 2) = col.1 - (Nr + 2) then vθm else 0) -
        ∑ k ∈ Finset.Icc 1 Nt, coeffB (row.1 - (Nr + 2)) (col.1 - (Nr + 2)) k * γ k else 0 := rfl

/-- Cylindrical geometrical forcing vector $r \cdot G(V)$. -/
def forcingVecG (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Fin (Nr + Nt + 3) → ℝ := fun row ↦ if row.1 = 0 then -(h * vrm) else if row.1 = 1 then
    h * (-vrm ^ 2 + vθm ^ 2 - ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) +
      ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1)) else if row.1 ≤ Nr + 1 then
    let i := row.1 - 1; h * (-vrm * α i + (if i ≤ Nt then 2 * vθm * γ i else 0) -
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA i j k * α j * α k + ∑ j ∈ Finset.Icc 1
      Nt, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k - ∑ j ∈ Finset.Icc 1 Nr,
      ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α k * α j) else if row.1 = Nr + 2 then -2 * h * (vrm *
    vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1)) else let i := row.1 -
    (Nr + 2); -h * (2 * vrm * γ i + (if i ≤ Nr then vθm * α i else 0) + ∑ j ∈ Finset.Icc 1 Nr,
    ∑ k ∈ Finset.Icc 1 Nt, (2 * coeffA i j k + coeffB i j k) * α j * γ k)
lemma forcingVecG_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    forcingVecG Nr Nt h vrm α vθm γ = fun row ↦ if row.1 = 0 then -(h * vrm) else if row.1 = 1 then
      h * (-vrm ^ 2 + vθm ^ 2 - ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) +
        ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1)) else if row.1 ≤ Nr + 1 then
      let i := row.1 - 1; h * (-vrm * α i + (if i ≤ Nt then 2 * vθm * γ i else 0) - ∑ j ∈
        Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA i j k * α j * α k + ∑ j ∈ Finset.Icc 1 Nt,
        ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k - ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈
        Finset.Icc 1 Nr, coeffB i j k * α k * α j) else if row.1 = Nr + 2 then -2 * h * (vrm * vθm
      + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1)) else let i := row.1 - (Nr +
      2); -h * (2 * vrm * γ i + (if i ≤ Nr then vθm * α i else 0) + ∑ j ∈ Finset.Icc 1 Nr,
      ∑ k ∈ Finset.Icc 1 Nt, (2 * coeffA i j k + coeffB i j k) * α j * γ k) := rfl
@[grind =] lemma forcingVecG_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row : Fin (Nr + Nt + 3)) : forcingVecG Nr Nt h vrm α vθm γ row =
      if row.1 = 0 then -(h * vrm) else if row.1 = 1 then h * (-vrm ^ 2 + vθm ^ 2 - ∑ j ∈
        Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) + ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 *
        (j : ℝ) + 1)) else if row.1 ≤ Nr + 1 then let i := row.1 - 1; h * (-vrm * α i + (if i ≤
        Nt then 2 * vθm * γ i else 0) - ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA i j k
        * α j * α k + ∑ j ∈ Finset.Icc 1 Nt, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α k * α j) else if row.1 =
        Nr + 2 then -2 * h * (vrm * vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 *
        (j : ℝ) + 1)) else let i := row.1 - (Nr + 2); -h * (2 * vrm * γ i + (if i ≤ Nr then vθm *
        α i else 0) + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, (2 * coeffA i j k +
        coeffB i j k) * α j * γ k) := rfl

/-- Viscous and slip source vector $S(V)$. -/
def sourceVecS (Nr Nt : ℕ) (ν lam h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Fin (Nr + Nt + 3) → ℝ := fun row ↦ if row.1 = 0 then 0 else if row.1 = 1 then -(ν / lam) *
  (vrm + ∑ j ∈ Finset.Icc 1 Nr, α j) else if row.1 ≤ Nr + 1 then -(2 * ((row.1 - 1 : ℕ) : ℝ) + 1)
  * (ν / lam) * (vrm + ∑ j ∈ Finset.Icc 1 Nr, α j * (1 + (lam / h) * coeffC (row.1 - 1) j)) else
  if row.1 = Nr + 2 then -(ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt, γ j) else -(2 * ((row.1 - (Nr
  + 2) : ℕ) : ℝ) + 1) * (ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt, γ j * (1 + (lam / h) *
  coeffC (row.1 - (Nr + 2)) j))
lemma sourceVecS_def (Nr Nt : ℕ) (ν lam h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    sourceVecS Nr Nt ν lam h vrm α vθm γ = fun row ↦ if row.1 = 0 then 0 else if row.1 = 1 then
      -(ν / lam) * (vrm + ∑ j ∈ Finset.Icc 1 Nr, α j) else if row.1 ≤ Nr + 1 then -(2 * ((row.1 -
      1 : ℕ) : ℝ) + 1) * (ν / lam) * (vrm + ∑ j ∈ Finset.Icc 1 Nr, α j * (1 + (lam / h) * coeffC
      (row.1 - 1) j)) else if row.1 = Nr + 2 then -(ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt, γ j)
      else -(2 * ((row.1 - (Nr + 2) : ℕ) : ℝ) + 1) * (ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt,
      γ j * (1 + (lam / h) * coeffC (row.1 - (Nr + 2)) j)) := rfl
@[grind =] lemma sourceVecS_apply (Nr Nt : ℕ) (ν lam h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) : sourceVecS Nr Nt ν lam h vrm α vθm γ row =
      if row.1 = 0 then 0 else if row.1 = 1 then -(ν / lam) * (vrm + ∑ j ∈ Finset.Icc 1 Nr, α j)
      else if row.1 ≤ Nr + 1 then -(2 * ((row.1 - 1 : ℕ) : ℝ) + 1) * (ν / lam) * (vrm + ∑ j ∈
      Finset.Icc 1 Nr, α j * (1 + (lam / h) * coeffC (row.1 - 1) j)) else if row.1 = Nr + 2 then
      -(ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt, γ j) else -(2 * ((row.1 - (Nr + 2) : ℕ) : ℝ) + 1)
      * (ν / lam) * (vθm + ∑ j ∈ Finset.Icc 1 Nt, γ j * (1 + (lam / h) *
      coeffC (row.1 - (Nr + 2)) j)) := rfl

/-- Analytical flux Jacobian $\frac{\partial F_r}{\partial V}$ evaluated at
`consVar Nr Nt h vrm α vθm γ`. Notice `h` appears only in the `(1, 0)` pressure term `g * h`. -/
def fluxJacobian (Nr Nt : ℕ) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (h : ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 1 then 1 else 0 else if row.1 = 1 then
      if col.1 = 0 then g * h - vrm ^ 2 - ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1)
      else if col.1 = 1 then 2 * vrm else if col.1 ≤ Nr + 1 then 2 * α (col.1 - 1) / (2 *
      ((col.1 - 1 : ℕ) : ℝ) + 1) else 0 else if row.1 ≤ Nr + 1 then if col.1 = 0 then -2 * vrm *
      α (row.1 - 1) - ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * α j *
      α k else if col.1 = 1 then 2 * α (row.1 - 1) else if col.1 ≤ Nr + 1 then (if row.1 - 1 =
      col.1 - 1 then 2 * vrm else 0) + ∑ k ∈ Finset.Icc 1 Nr, (coeffA (row.1 - 1) (col.1 - 1) k +
      coeffA (row.1 - 1) k (col.1 - 1)) * α k else 0 else if row.1 = Nr + 2 then if col.1 = 0 then
      -vrm * vθm - ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1) else if col.1 = 1
      then vθm else if col.1 ≤ Nr + 1 then if col.1 - 1 ≤ Nt then γ (col.1 - 1) / (2 * ((col.1 - 1
      : ℕ) : ℝ) + 1) else 0 else if col.1 = Nr + 2 then vrm else if col.1 - (Nr + 2) ≤ Nr then
      α (col.1 - (Nr + 2)) / (2 * ((col.1 - (Nr + 2) : ℕ) : ℝ) + 1) else 0 else let i := row.1 -
      (Nr + 2); if col.1 = 0 then -(vrm * γ i + (if i ≤ Nr then vθm * α i else 0)) - ∑ j ∈
      Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k else if col.1 = 1 then γ i
      else if col.1 ≤ Nr + 1 then (if i = col.1 - 1 then vθm else 0) + ∑ k ∈ Finset.Icc 1 Nt,
      coeffA i (col.1 - 1) k * γ k else if col.1 = Nr + 2 then if i ≤ Nr then α i else 0 else
      (if i = col.1 - (Nr + 2) then vrm else 0) + ∑ j ∈ Finset.Icc 1 Nr,
        coeffA i j (col.1 - (Nr + 2)) * α j
lemma fluxJacobian_def (Nr Nt : ℕ) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (h : ℝ) :
    fluxJacobian Nr Nt g vrm α vθm γ h = Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 1
      then 1 else 0 else if row.1 = 1 then if col.1 = 0 then g * h - vrm ^ 2 - ∑ j ∈ Finset.Icc 1
      Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) else if col.1 = 1 then 2 * vrm else if col.1 ≤ Nr + 1 then
      2 * α (col.1 - 1) / (2 * ((col.1 - 1 : ℕ) : ℝ) + 1) else 0 else if row.1 ≤ Nr + 1 then if
      col.1 = 0 then -2 * vrm * α (row.1 - 1) - ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr,
      coeffA (row.1 - 1) j k * α j * α k else if col.1 = 1 then 2 * α (row.1 - 1) else if col.1 ≤
      Nr + 1 then (if row.1 - 1 = col.1 - 1 then 2 * vrm else 0) + ∑ k ∈ Finset.Icc 1 Nr, (coeffA
      (row.1 - 1) (col.1 - 1) k + coeffA (row.1 - 1) k (col.1 - 1)) * α k else 0 else if row.1 =
      Nr + 2 then if col.1 = 0 then -vrm * vθm - ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 *
      (j : ℝ) + 1) else if col.1 = 1 then vθm else if col.1 ≤ Nr + 1 then if col.1 - 1 ≤ Nt then
      γ (col.1 - 1) / (2 * ((col.1 - 1 : ℕ) : ℝ) + 1) else 0 else if col.1 = Nr + 2 then vrm else
      if col.1 - (Nr + 2) ≤ Nr then α (col.1 - (Nr + 2)) / (2 * ((col.1 - (Nr + 2) : ℕ) : ℝ) + 1)
      else 0 else let i := row.1 - (Nr + 2); if col.1 = 0 then -(vrm * γ i + (if i ≤ Nr then vθm *
      α i else 0)) - ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k else
      if col.1 = 1 then γ i else if col.1 ≤ Nr + 1 then (if i = col.1 - 1 then vθm else 0) + ∑ k ∈
      Finset.Icc 1 Nt, coeffA i (col.1 - 1) k * γ k else if col.1 = Nr + 2 then if i ≤ Nr then α i
      else 0 else (if i = col.1 - (Nr + 2) then vrm else 0) + ∑ j ∈ Finset.Icc 1 Nr, coeffA i j
      (col.1 - (Nr + 2)) * α j := rfl
@[grind =] lemma fluxJacobian_apply (Nr Nt : ℕ) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (h : ℝ) (row col : Fin (Nr + Nt + 3)) : fluxJacobian Nr Nt g vrm α vθm γ h row col =
      if row.1 = 0 then if col.1 = 1 then 1 else 0 else if row.1 = 1 then if col.1 = 0 then g * h
        - vrm ^ 2 - ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) else if col.1 = 1 then
        2 * vrm else if col.1 ≤ Nr + 1 then 2 * α (col.1 - 1) / (2 * ((col.1 - 1 : ℕ) : ℝ) + 1) else
        0 else if row.1 ≤ Nr + 1 then if col.1 = 0 then -2 * vrm * α (row.1 - 1) - ∑ j ∈
        Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * α j * α k else if col.1 = 1
        then 2 * α (row.1 - 1) else if col.1 ≤ Nr + 1 then (if row.1 - 1 = col.1 - 1 then 2 * vrm
        else 0) + ∑ k ∈ Finset.Icc 1 Nr, (coeffA (row.1 - 1) (col.1 - 1) k + coeffA (row.1 - 1) k
        (col.1 - 1)) * α k else 0 else if row.1 = Nr + 2 then if col.1 = 0 then -vrm * vθm - ∑ j ∈
        Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1) else if col.1 = 1 then vθm else if
        col.1 ≤ Nr + 1 then if col.1 - 1 ≤ Nt then γ (col.1 - 1) / (2 * ((col.1 - 1 : ℕ) : ℝ) + 1)
        else 0 else if col.1 = Nr + 2 then vrm else if col.1 - (Nr + 2) ≤ Nr then α (col.1 - (Nr +
        2)) / (2 * ((col.1 - (Nr + 2) : ℕ) : ℝ) + 1) else 0 else let i := row.1 - (Nr + 2); if
        col.1 = 0 then -(vrm * γ i + (if i ≤ Nr then vθm * α i else 0)) - ∑ j ∈ Finset.Icc 1 Nr,
        ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k else if col.1 = 1 then γ i else if col.1 ≤
        Nr + 1 then (if i = col.1 - 1 then vθm else 0) + ∑ k ∈ Finset.Icc 1 Nt, coeffA i (col.1 -
        1) k * γ k else if col.1 = Nr + 2 then if i ≤ Nr then α i else 0 else (if i = col.1 - (Nr +
        2) then vrm else 0) + ∑ j ∈ Finset.Icc 1 Nr, coeffA i j (col.1 - (Nr + 2)) * α j := rfl

/-- Full ASWME system matrix $A_A^{(N_r, N_\theta)} = \frac{\partial F_r}{\partial V} - Q_r$. -/
def aswmeMatrix (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  fluxJacobian Nr Nt g vrm α vθm γ h - nonconsMatQ Nr Nt vrm α vθm γ
lemma aswmeMatrix_def (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    aswmeMatrix Nr Nt h g vrm α vθm γ =
      fluxJacobian Nr Nt g vrm α vθm γ h - nonconsMatQ Nr Nt vrm α vθm γ := rfl
@[grind =] lemma aswmeMatrix_apply (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin (Nr + Nt + 3)) : aswmeMatrix Nr Nt h g vrm α vθm γ row col =
      fluxJacobian Nr Nt g vrm α vθm γ h row col - nonconsMatQ Nr Nt vrm α vθm γ row col := rfl

/-- Hyperbolic axisymmetric system matrix $A_{HA}^{(N_r, N_\theta)}$, obtained by linearizing
`aswmeMatrix` around linear velocity deviations ($\alpha_j = \gamma_j = 0$ for $j \ge 2$). -/
def haswmeMatrix (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  aswmeMatrix Nr Nt h g vrm (fun j ↦ if j = 1 then α₁ else 0) vθm (fun j ↦ if j = 1 then γ₁ else 0)
lemma haswmeMatrix_def (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁ = aswmeMatrix Nr Nt h g vrm
      (fun j ↦ if j = 1 then α₁ else 0) vθm (fun j ↦ if j = 1 then γ₁ else 0) := rfl
@[grind =] lemma haswmeMatrix_apply (Nr Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ)
    (row col : Fin (Nr + Nt + 3)) : haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁ row col =
      aswmeMatrix Nr Nt h g vrm (fun j ↦ if j = 1 then α₁ else 0) vθm
        (fun j ↦ if j = 1 then γ₁ else 0) row col := rfl

-- ## 2. Galerkin flux, angular non-conservative, and forcing projection theorems

/-- Galerkin projection of the mean radial momentum flux $F_r^0$. -/
theorem galerkin_flux_r0 (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    h * (∫ ζ in (0 : ℝ)..1, (sigmaVel vrm α Nr ζ) ^ 2) + g / 2 * h ^ 2 =
      fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVr Nr Nt) := by
  have hsq : ∫ ζ in (0 : ℝ)..1, (sigmaVel vrm α Nr ζ) ^ 2 =
      vrm ^ 2 + ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) := by
    simpa only [sq, min_self] using integral_sigmaVel_mul_sigmaVel vrm α Nr vrm α Nr
  rw [hsq, fluxRadial_consVar_idxVr Nr Nt hh]

/-- Galerkin projection of the mean angular radial flux $\tilde{F}_r^0$. -/
theorem galerkin_flux_t0 (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    h * ∫ ζ in (0 : ℝ)..1, sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ =
      fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVt Nr Nt) := by
  rw [integral_sigmaVel_mul_sigmaVel, fluxRadial_consVar_idxVt Nr Nt hh]

/-- Galerkin projection of the $i$-th radial moment flux $F_r^i$ ($1 \le i \le N_r$). -/
theorem galerkin_flux_ri (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr) {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (2 * (i : ℝ) + 1) * h * ∫ ζ in (0 : ℝ)..1, phi i ζ * (sigmaVel vrm α Nr ζ) ^ 2 =
      fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxAlpha Nr Nt i hi1 hiN) := by
  have h0 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vrm α Nr vrm α Nr
  simp only [hiN, ↓reduceIte] at h0
  rw [show (fun ζ ↦ phi i ζ * (sigmaVel vrm α Nr ζ) ^ 2) = fun ζ ↦ phi i ζ * sigmaVel vrm α Nr ζ *
    sigmaVel vrm α Nr ζ from funext fun _ ↦ by ring, show (2 * (i : ℝ) + 1) * h *
    ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vrm α Nr ζ = h * ((2 * (i : ℝ) +
    1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vrm α Nr ζ) by ring,
    h0, fluxRadial_consVar_idxAlpha Nr Nt i hi1 hiN hh]; ring_nf

/-- Galerkin projection of the $i$-th angular moment radial flux $\tilde{F}_r^i$
($1 \le i \le N_\theta$). -/
theorem galerkin_flux_ti (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt) {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (2 * (i : ℝ) + 1) * h *
        ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ =
      fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxGamma Nr Nt i hi1 hiN) := by
  have h0 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vrm α Nr vθm γ Nt
  simp only [hiN, ↓reduceIte] at h0
  rw [show (2 * (i : ℝ) + 1) * h * ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ *
    sigmaVel vθm γ Nt ζ = h * ((2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ *
    sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ) by ring, h0, fluxRadial_consVar_idxGamma Nr Nt i
    hi1 hiN hh]; simp only [mul_ite, mul_zero]

/-- Galerkin projection of the mean radial angular flux $F_\theta^0$ (`h ≠ 0`). -/
theorem galerkin_fluxTheta_r0 (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    h * ∫ ζ in (0 : ℝ)..1, sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ =
      fluxTheta Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVr Nr Nt) := by
  rw [integral_sigmaVel_mul_sigmaVel]; simp only [fluxTheta_apply, idxVr_val,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, consVar_idxH, consVar_idxVr, consVar_idxVt]
  rw [sum_div_h_pair hh _ _ α γ (consAlpha_mem h vrm α vθm γ (min_le_left _ _))
    (consGamma_mem h vrm α vθm γ (min_le_right _ _))]
  field_simp [hh]

/-- Galerkin projection of the mean angular flux $\tilde{F}_\theta^0$ (`h ≠ 0`). -/
theorem galerkin_fluxTheta_t0 (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    h * (∫ ζ in (0 : ℝ)..1, (sigmaVel vθm γ Nt ζ) ^ 2) + g / 2 * h ^ 2 =
      fluxTheta Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxVt Nr Nt) := by
  have hsq : ∫ ζ in (0 : ℝ)..1, (sigmaVel vθm γ Nt ζ) ^ 2 =
      vθm ^ 2 + ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1) := by
    simpa only [sq, min_self] using integral_sigmaVel_mul_sigmaVel vθm γ Nt vθm γ Nt
  rw [hsq]; simp only [fluxTheta_apply, idxVt_val, show Nr + 2 ≠ 0 by omega,
    show Nr + 2 ≠ 1 by omega, show ¬(Nr + 2 ≤ Nr + 1) by omega, ↓reduceIte,
    consVar_idxH, consVar_idxVt]
  rw [sum_div_h_sq hh _ γ (consGamma_mem h vrm α vθm γ le_rfl)]; field_simp [hh]

/-- Galerkin projection of the $i$-th radial angular flux $F_\theta^i$ (`h ≠ 0`). -/
theorem galerkin_fluxTheta_ri (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr) {h : ℝ}
    (hh : h ≠ 0) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (2 * (i : ℝ) + 1) * h *
        ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ =
      fluxTheta Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxAlpha Nr Nt i hi1 hiN) := by
  have h0 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vrm α Nr vθm γ Nt
  simp only [hiN, ↓reduceIte] at h0
  rw [show (2 * (i : ℝ) + 1) * h * ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ *
    sigmaVel vθm γ Nt ζ = h * ((2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ *
    sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ) by ring, h0]
  simp only [fluxTheta_apply, idxAlpha_val, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
    show i + 1 ≤ Nr + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, consVar_idxH, consVar_idxVr,
    consVar_idxVt]
  rw [sum2_coeffA_div_h hh _ _ α γ (consAlpha_mem h vrm α vθm γ le_rfl)
    (consGamma_mem h vrm α vθm γ le_rfl)]
  by_cases hiNt : i ≤ Nt
  · simp only [consGamma_consVar, consAlpha_consVar, hi1, hiN, hiNt, and_self, ↓reduceIte]
    field_simp [hh]
  · simp only [consGamma_consVar, consAlpha_consVar, hi1, hiN, hiNt, and_false, and_self,
      ↓reduceIte, mul_zero, zero_add]; field_simp [hh]

/-- Galerkin projection of the $i$-th angular moment flux $\tilde{F}_\theta^i$ (`h ≠ 0`). -/
theorem galerkin_fluxTheta_ti (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt) {h : ℝ}
    (hh : h ≠ 0) (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (2 * (i : ℝ) + 1) * h * ∫ ζ in (0 : ℝ)..1, phi i ζ * (sigmaVel vθm γ Nt ζ) ^ 2 =
      fluxTheta Nr Nt g (consVar Nr Nt h vrm α vθm γ) (idxGamma Nr Nt i hi1 hiN) := by
  have h0 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vθm γ Nt vθm γ Nt
  simp only [hiN, ↓reduceIte] at h0
  rw [show (fun ζ ↦ phi i ζ * (sigmaVel vθm γ Nt ζ) ^ 2) = fun ζ ↦ phi i ζ * sigmaVel vθm γ Nt ζ *
    sigmaVel vθm γ Nt ζ from funext fun _ ↦ by ring, show (2 * (i : ℝ) + 1) * h *
    ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vθm γ Nt ζ * sigmaVel vθm γ Nt ζ = h * ((2 * (i : ℝ) +
    1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vθm γ Nt ζ * sigmaVel vθm γ Nt ζ) by ring, h0]
  simp only [fluxTheta_apply, idxGamma_val, show Nr + 2 + i ≠ 0 by omega,
    show Nr + 2 + i ≠ 1 by omega, show ¬(Nr + 2 + i ≤ Nr + 1) by omega,
    show Nr + 2 + i ≠ Nr + 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left, consVar_idxH,
    consVar_idxVt]
  rw [consGamma_consVar, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hi1, hiN⟩ hn),
    sum2_coeffA_div_h hh _ _ γ γ (consGamma_mem h vrm α vθm γ le_rfl)
      (consGamma_mem h vrm α vθm γ le_rfl)]
  field_simp [hh]; ring

private lemma sum_fin_shift_fin (Nr Nt : ℕ) (f : ℕ → ℝ) :
    (∑ col : Fin (Nr + Nt + 3), if Nr + 3 ≤ col.1 then f (col.1 - (Nr + 2)) else 0) =
      ∑ j : Fin Nt, f (j.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if Nr + 3 ≤ x then f (x - (Nr + 2)) else 0),
    show Nr + Nt + 3 = (Nr + 3) + Nt by omega, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (Nr + 3), if Nr + 3 ≤ x then f (x - (Nr + 2)) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx)
      (by omega)
  have hr : (∑ x ∈ Finset.range Nt, if Nr + 3 ≤ Nr + 3 + x then f (Nr + 3 + x - (Nr + 2)) else 0)
      = ∑ x ∈ Finset.range Nt, f (x + 1) := Finset.sum_congr rfl fun x _ ↦ by
    rw [ite_eq_left_iff.mpr (by omega), show Nr + 3 + x - (Nr + 2) = x + 1 by omega]
  rw [hz, zero_add, hr, ← Fin.sum_univ_eq_sum_range (fun x ↦ f (x + 1))]

private lemma nonconsMatQTheta_sum_shift (Nr Nt i N : ℕ) (v : ℝ)
    (c : ℕ → ℝ) (dθV : Fin (Nr + Nt + 3) → ℝ) :
    (∑ col : Fin (Nr + Nt + 3), (if Nr + 3 ≤ col.1 then
        ((if i = col.1 - (Nr + 2) then v else 0) -
          ∑ k ∈ Finset.Icc 1 N, coeffB i (col.1 - (Nr + 2)) k * c k) else 0) * dθV col) =
      (∑ j : Fin Nt, (if i = j.1 + 1 then v else 0) * dθV ⟨Nr + 3 + j.1, by omega⟩) -
        ∑ j : Fin Nt, ∑ k ∈ Finset.Icc 1 N,
          coeffB i (j.1 + 1) k * c k * dθV ⟨Nr + 3 + j.1, by omega⟩ := by
  let f : ℕ → ℝ := fun m ↦ ((if i = m then v else 0) - ∑ k ∈ Finset.Icc 1 N, coeffB i m k * c k) *
    (if hm : m ≤ Nt then dθV ⟨Nr + 2 + m, by omega⟩ else 0)
  have hcongr : ∀ col : Fin (Nr + Nt + 3), (if Nr + 3 ≤ col.1 then ((if i = col.1
      - (Nr + 2) then v else 0) - ∑ k ∈ Finset.Icc 1 N, coeffB i (col.1 - (Nr + 2)) k * c k)
      else 0) * dθV col = if Nr + 3 ≤ col.1 then f (col.1 - (Nr + 2)) else 0 := fun col ↦ by
    by_cases hc : Nr + 3 ≤ col.1
    · have hcol : (⟨Nr + 2 + (col.1 - (Nr + 2)), by omega⟩ : Fin (Nr + Nt + 3)) = col :=
        Fin.ext (by dsimp; omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      dsimp only [f]; simp only [show col.1 - (Nr + 2) ≤ Nt by omega, ↓reduceDIte, hcol]
    · simp [hc]
  rw [Finset.sum_congr rfl (fun col _ ↦ hcongr col), sum_fin_shift_fin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + 1 ≤ Nt := j.isLt
  dsimp only [f]; simp only [hj, ↓reduceDIte, show Nr + 2 + (j.1 + 1) = Nr + 3 + j.1 by omega,
    sub_mul, Finset.sum_mul]

/-- Radial moment $i$ action of $Q_\theta$ on a vector `dθV`. -/
theorem nonconsMatQTheta_mulVec_idxAlpha (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr)
    (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (dθV : Fin (Nr + Nt + 3) → ℝ) :
    (nonconsMatQTheta Nr Nt vrm α vθm γ *ᵥ dθV) (idxAlpha Nr Nt i hi1 hiN) =
      (if hiNt : i ≤ Nt then vrm * dθV ⟨Nr + 2 + i, by omega⟩ else 0) -
        ∑ j : Fin Nt, ∑ k ∈ Finset.Icc 1 Nr,
          coeffB i (j.1 + 1) k * α k * dθV ⟨Nr + 3 + j.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  simp only [nonconsMatQTheta_apply, idxAlpha_val, show i + 1 ≠ 0 by omega,
    show i + 1 ≠ 1 by omega, show i + 1 ≤ Nr + 1 by omega, show i + 1 ≠ Nr + 2 by omega,
    false_or, ↓reduceIte, Nat.add_sub_cancel]
  rw [nonconsMatQTheta_sum_shift Nr Nt i Nr vrm α dθV]; congr 1
  by_cases hiNt : i ≤ Nt
  · simp only [hiNt, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i - 1, by omega⟩ (fun j _ hj ↦ by
      rw [ite_eq_right_iff.mpr fun he ↦ absurd (Fin.ext (by dsimp; omega)) hj, zero_mul])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hfin : (⟨Nr + 3 + (⟨i - 1, by omega⟩ : Fin Nt).1, by omega⟩ : Fin (Nr + Nt + 3)) =
        ⟨Nr + 2 + i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ite_eq_left_iff.mpr (by dsimp; omega), hfin]
  · simp only [hiNt, ↓reduceDIte]; exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show i ≠ j.1 + 1 from fun he ↦ hiNt (by have := j.isLt; omega)]

/-- Angular moment $i$ action of $Q_\theta$ on a vector `dθV`. -/
theorem nonconsMatQTheta_mulVec_idxGamma (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt)
    (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (dθV : Fin (Nr + Nt + 3) → ℝ) :
    (nonconsMatQTheta Nr Nt vrm α vθm γ *ᵥ dθV) (idxGamma Nr Nt i hi1 hiN) =
      vθm * dθV ⟨Nr + 2 + i, by omega⟩ - ∑ j : Fin Nt,
        ∑ k ∈ Finset.Icc 1 Nt, coeffB i (j.1 + 1) k * γ k * dθV ⟨Nr + 3 + j.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  simp only [nonconsMatQTheta_apply, idxGamma_val, show Nr + 2 + i ≠ 0 by omega,
    show Nr + 2 + i ≠ 1 by omega, show ¬(Nr + 2 + i ≤ Nr + 1) by omega,
    show Nr + 2 + i ≠ Nr + 2 by omega, false_or, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [nonconsMatQTheta_sum_shift Nr Nt i Nt vθm γ dθV, Finset.sum_eq_single ⟨i - 1, by omega⟩
    (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr fun he ↦ absurd (Fin.ext (by dsimp; omega)) hj,
      zero_mul]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  have hfin : (⟨Nr + 3 + (⟨i - 1, by omega⟩ : Fin Nt).1, by omega⟩ : Fin (Nr + Nt + 3)) =
      ⟨Nr + 2 + i, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [ite_eq_left_iff.mpr (by dsimp; omega), hfin]

/-- Mass-balance cylindrical forcing component: $-(h v_{r,m}) = (r \cdot G(V))_0$. -/
theorem galerkin_forcing_h (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    -(h * vrm) = forcingVecG Nr Nt h vrm α vθm γ (idxH Nr Nt) := by
  simp [forcingVecG_apply, idxH_val]

/-- Galerkin projection of the mean radial geometrical forcing $G_0 = (r \cdot G(V))_1$. -/
theorem galerkin_forcing_r0 (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    h * ∫ ζ in (0 : ℝ)..1, ((sigmaVel vθm γ Nt ζ) ^ 2 - (sigmaVel vrm α Nr ζ) ^ 2) =
      forcingVecG Nr Nt h vrm α vθm γ (idxVr Nr Nt) := by
  have ht := integral_sigmaVel_mul_sigmaVel vθm γ Nt vθm γ Nt
  have hr := integral_sigmaVel_mul_sigmaVel vrm α Nr vrm α Nr
  simp only [← sq, min_self] at ht hr
  rw [intervalIntegral.integral_sub (f := fun ζ ↦ (sigmaVel vθm γ Nt ζ) ^ 2)
    (g := fun ζ ↦ (sigmaVel vrm α Nr ζ) ^ 2) (iint (by fun_prop)) (iint (by fun_prop)), ht, hr]
  simp only [forcingVecG_apply, idxVr_val, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; ring

/-- Galerkin projection of the mean angular geometrical forcing $\tilde{G}_0$. -/
theorem galerkin_forcing_t0 (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    -2 * h * ∫ ζ in (0 : ℝ)..1, sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ =
      forcingVecG Nr Nt h vrm α vθm γ (idxVt Nr Nt) := by
  rw [integral_sigmaVel_mul_sigmaVel, forcingVecG_apply, idxVt_val]
  split_ifs <;> first | contradiction | omega | rfl

/-- Galerkin projection of the $i$-th radial moment forcing $G_i$ ($1 \le i \le N_r$). -/
theorem galerkin_forcing_ri (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr) (h vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    -h * ((2 * (i : ℝ) + 1) * (∫ ζ in (0 : ℝ)..1,
        phi i ζ * ((sigmaVel vrm α Nr ζ) ^ 2 - (sigmaVel vθm γ Nt ζ) ^ 2)) +
      (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
        (derivative (phiPoly i)).eval ζ * sigmaVel vrm α Nr ζ * vertCouplingInt α Nr ζ) =
      forcingVecG Nr Nt h vrm α vθm γ (idxAlpha Nr Nt i hi1 hiN) := by
  have h1 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vrm α Nr vrm α Nr
  have h2 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vθm γ Nt vθm γ Nt
  have h3 := integral_deriv_phi_mul_sigmaVel_mul_vertCoupling hi1 vrm α Nr α Nr
  simp only [hiN, ↓reduceIte] at h1 h3
  have hsplit : ∫ ζ in (0 : ℝ)..1, phi i ζ * ((sigmaVel vrm α Nr ζ) ^ 2 - (sigmaVel vθm γ Nt ζ) ^
      2) = (∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vrm α Nr ζ) -
      ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vθm γ Nt ζ * sigmaVel vθm γ Nt ζ := by
    rw [show (fun ζ ↦ phi i ζ * ((sigmaVel vrm α Nr ζ) ^ 2 - (sigmaVel vθm γ Nt ζ) ^ 2)) =
      fun ζ ↦ phi i ζ * sigmaVel vrm α Nr ζ * sigmaVel vrm α Nr ζ - phi i ζ * sigmaVel vθm γ Nt ζ
      * sigmaVel vθm γ Nt ζ from funext fun _ ↦ by ring]
    exact intervalIntegral.integral_sub (iint (by fun_prop)) (iint (by fun_prop))
  simp only [forcingVecG_apply, idxAlpha_val, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
    show i + 1 ≤ Nr + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [hsplit, mul_sub, h1, h2]
  have h3' : (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * sigmaVel vrm
      α Nr ζ * vertCouplingInt α Nr ζ = -(vrm * α i - ∑ j ∈ Finset.Icc 1 Nr,
        ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α k * α j) := by linarith [h3]
  rw [h3']; split_ifs <;> ring

/-- Galerkin projection of the $i$-th angular moment forcing $\tilde{G}_i$
($1 \le i \le N_\theta$). -/
theorem galerkin_forcing_ti (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt) (h vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    -h * ((2 * (i : ℝ) + 1) * (∫ ζ in (0 : ℝ)..1,
        phi i ζ * (2 * sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ)) +
      (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
        (derivative (phiPoly i)).eval ζ * sigmaVel vθm γ Nt ζ * vertCouplingInt α Nr ζ) =
      forcingVecG Nr Nt h vrm α vθm γ (idxGamma Nr Nt i hi1 hiN) := by
  have h1 := integral_phi_mul_sigmaVel_mul_sigmaVel hi1 vrm α Nr vθm γ Nt
  have h3 := integral_deriv_phi_mul_sigmaVel_mul_vertCoupling hi1 vθm γ Nt α Nr
  simp only [hiN, ↓reduceIte] at h1
  have hmul : (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * (2 * sigmaVel vrm α Nr ζ *
      sigmaVel vθm γ Nt ζ) = 2 * ((2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ *
        sigmaVel vθm γ Nt ζ * sigmaVel vrm α Nr ζ) := by
    rw [show (fun ζ ↦ phi i ζ * (2 * sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ)) = fun ζ ↦ 2 *
      (phi i ζ * sigmaVel vθm γ Nt ζ * sigmaVel vrm α Nr ζ) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]; ring
  have h1' : (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vθm γ Nt ζ *
      sigmaVel vrm α Nr ζ = (if i ≤ Nr then vθm * α i else 0) + vrm * γ i +
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k := by
    rw [show (fun ζ ↦ phi i ζ * sigmaVel vθm γ Nt ζ * sigmaVel vrm α Nr ζ) = fun ζ ↦ phi i ζ *
      sigmaVel vrm α Nr ζ * sigmaVel vθm γ Nt ζ from funext fun _ ↦ by ring, h1]
    by_cases hN : i ≤ Nr
    · simp only [hN, ↓reduceIte]; ring
    · simp only [hN, ↓reduceIte]; ring
  have h3' : (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ *
      sigmaVel vθm γ Nt ζ * vertCouplingInt α Nr ζ = -((if i ≤ Nr then vθm * α i else 0) -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffB i j k * γ k * α j) := by linarith [h3]
  have hsum : 2 * ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k +
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffB i j k * γ k * α j =
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, (2 * coeffA i j k + coeffB i j k) * α j * γ k
      := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [forcingVecG_apply, idxGamma_val, show Nr + 2 + i ≠ 0 by omega,
    show Nr + 2 + i ≠ 1 by omega, show ¬(Nr + 2 + i ≤ Nr + 1) by omega,
    show Nr + 2 + i ≠ Nr + 2 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hmul, h1', h3']; by_cases hNr : i ≤ Nr <;> simp only [hNr, ↓reduceIte] <;>
    linear_combination -h * hsum

-- ## 3. Fréchet derivative of `fluxRadial`, axisymmetric reduction, and primitive Jacobian

private def idxA (Nr Nt j : ℕ) : Fin (Nr + Nt + 3) := ⟨min (j + 1) (Nr + 1), by omega⟩
private def idxG (Nr Nt k : ℕ) : Fin (Nr + Nt + 3) := ⟨min (Nr + 2 + k) (Nr + Nt + 2), by omega⟩
private lemma idxA_eq {Nr Nt j : ℕ} (hj : j ≤ Nr) : idxA Nr Nt j = ⟨j + 1, by omega⟩ :=
  Fin.ext (by simp [idxA, min_eq_left (by omega : j + 1 ≤ Nr + 1)])
private lemma idxG_eq {Nr Nt k : ℕ} (hk : k ≤ Nt) : idxG Nr Nt k = ⟨Nr + 2 + k, by omega⟩ :=
  Fin.ext (by simp [idxG, min_eq_left (by omega : Nr + 2 + k ≤ Nr + Nt + 2)])
private lemma idxA_val {Nr Nt j : ℕ} (_ : 1 ≤ j) (hj : j ≤ Nr) : (idxA Nr Nt j).1 = j + 1 := by
  simp [idxA_eq hj]
private lemma idxG_val {Nr Nt k : ℕ} (_ : 1 ≤ k) (hk : k ≤ Nt) :
    (idxG Nr Nt k).1 = k + (Nr + 2) := by simp [idxG_eq hk]; omega

private lemma clm_pi_ext_single {n : ℕ} (L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ)
    (h : ∀ col : Fin n, L₁ (Pi.single col 1) = L₂ (Pi.single col 1)) : L₁ = L₂ := by
  ext x; have hx : x = ∑ col : Fin n, x col • Pi.single col (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun col _ ↦ by rw [h col]

private lemma single_ite_eq {n : ℕ} (a b : Fin n) (x : ℝ) :
    x * (if a = b then (1 : ℝ) else 0) = if b.1 = a.1 then x else 0 := by
  by_cases h : b.1 = a.1
  · simp [h, show a = b from Fin.ext h.symm]
  · simp [h, show a ≠ b from fun e ↦ h (congrArg Fin.val e).symm]

private lemma proj_toLinear_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (row col : Fin n) :
    ((ContinuousLinearMap.proj (R := ℝ) row).comp ((Matrix.toLin (Pi.basisFun ℝ _)
      (Pi.basisFun ℝ _) M).toContinuousLinearMap)) (Pi.single col 1) = M row col := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [show Pi.single col (1 : ℝ) = Pi.basisFun ℝ (Fin n) col by rw [Pi.basisFun_apply],
    Matrix.toLin_self]; simp [Pi.basisFun_apply, Pi.single_apply]

private lemma toLin_clm_eq_pi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) M).toContinuousLinearMap =
      ContinuousLinearMap.pi fun row ↦ (ContinuousLinearMap.proj (R := ℝ) row).comp
        ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) M).toContinuousLinearMap) := rfl

private lemma sum_Icc_ite_eq {N n : ℕ} (f : ℕ → ℝ) (idx : ℕ → Fin n) (a : ℕ)
    (hidx : ∀ j, 1 ≤ j → j ≤ N → (idx j).1 = j + a) (col : Fin n) :
    (∑ j ∈ Finset.Icc 1 N, if idx j = col then f j else 0) =
      if a + 1 ≤ col.1 ∧ col.1 ≤ N + a then f (col.1 - a) else 0 := by
  by_cases hmem : a + 1 ≤ col.1 ∧ col.1 ≤ N + a
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
    have hc : col.1 - a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
    rw [Finset.sum_eq_single (col.1 - a) (fun j hj _ ↦ by
      have hj' := Finset.mem_Icc.mp hj; simp [show idx j ≠ col from fun h ↦ by
        have hv := congrArg Fin.val h; rw [hidx j hj'.1 hj'.2] at hv; omega])
      (fun hnot ↦ absurd hc hnot)]
    have hc' := Finset.mem_Icc.mp hc
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Fin.ext (by rw [hidx _ hc'.1 hc'.2]; omega)) hn)]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hmem)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj; simp [show idx j ≠ col from fun h ↦ by
        have hv := congrArg Fin.val h; rw [hidx j hj'.1 hj'.2] at hv; omega]

private lemma hasFDerivAt_coord_mul_div {n : ℕ} [NeZero n] (V : Fin n → ℝ) {h : ℝ}
    (hV0 : V 0 = h) (hh : h ≠ 0) (c : ℝ) (a b : Fin n) {va vb : ℝ}
    (hVa : V a = h * va) (hVb : V b = h * vb) :
    HasFDerivAt (fun W : Fin n → ℝ ↦ c * W a * W b / W 0) ((c * vb) • ContinuousLinearMap.proj
      (R := ℝ) a + (c * va) • ContinuousLinearMap.proj (R := ℝ) b -
        (c * va * vb) • ContinuousLinearMap.proj (R := ℝ) 0) V := by
  have ha := (ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt (x := V)
  have hb := (ContinuousLinearMap.proj (R := ℝ) b).hasFDerivAt (x := V)
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin n)).hasFDerivAt (x := V)
  have hinv : HasFDerivAt (fun W : Fin n → ℝ ↦ (W 0)⁻¹)
      ((-(V 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) 0) V := by
    refine ((hasDerivAt_inv (by simpa [hV0] using hh)).comp_hasFDerivAt V h0).congr_fderiv ?_
    ext x; simp [smul_eq_mul]
  have hnum : HasFDerivAt (fun W : Fin n → ℝ ↦ c * W a * W b) ((c * V b) •
      ContinuousLinearMap.proj (R := ℝ) a + (c * V a) • ContinuousLinearMap.proj (R := ℝ) b) V := by
    refine ((ha.const_mul c).fun_mul hb).congr_fderiv ?_; ext x; simp [smul_eq_mul]; ring
  refine ((hnum.fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun W ↦ by
    simp [div_eq_mul_inv])).congr_fderiv ?_
  ext x; simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hV0, hVa, hVb]
  field_simp [hh]; ring

private lemma sum1_coordMulDiv_single {n N : ℕ} [NeZero n] (c v₁ v₂ : ℕ → ℝ)
    (idx₁ idx₂ : ℕ → Fin n) (a₁ a₂ : ℕ) (h₁ : ∀ j, 1 ≤ j → j ≤ N → (idx₁ j).1 = j + a₁)
    (h₂ : ∀ j, 1 ≤ j → j ≤ N → (idx₂ j).1 = j + a₂) (col : Fin n) :
    ((∑ j ∈ Finset.Icc 1 N, ((c j * v₂ j) • ContinuousLinearMap.proj (R := ℝ) (idx₁ j) +
       (c j * v₁ j) • ContinuousLinearMap.proj (R := ℝ) (idx₂ j) -
       (c j * v₁ j * v₂ j) • ContinuousLinearMap.proj (R := ℝ) 0) : (Fin n → ℝ) →L[ℝ] ℝ))
        (Pi.single col 1) = (if a₁ + 1 ≤ col.1 ∧ col.1 ≤ N + a₁ then c (col.1 - a₁) *
        v₂ (col.1 - a₁) else 0) + (if a₂ + 1 ≤ col.1 ∧ col.1 ≤ N + a₂ then c (col.1 - a₂) *
        v₁ (col.1 - a₂) else 0) - (if col.1 = 0 then
        ∑ j ∈ Finset.Icc 1 N, c j * v₁ j * v₂ j else 0) := by
  simp only [FunLike.coe_sum, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ x ∈ Finset.Icc 1 N, c x * v₂ x * if idx₁ x = col then 1 else 0) =
      ∑ x ∈ Finset.Icc 1 N, if idx₁ x = col then c x * v₂ x else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have s2 : (∑ x ∈ Finset.Icc 1 N, c x * v₁ x * if idx₂ x = col then 1 else 0) =
      ∑ x ∈ Finset.Icc 1 N, if idx₂ x = col then c x * v₁ x else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have s3 : (∑ x ∈ Finset.Icc 1 N, c x * v₁ x * v₂ x * if (0 : Fin n) = col then 1 else 0) =
      if col.1 = 0 then ∑ j ∈ Finset.Icc 1 N, c j * v₁ j * v₂ j else 0 := by
    by_cases h0 : col.1 = 0
    · simp [h0, show (0 : Fin n) = col from Fin.ext h0.symm]
    · simp [h0, show (0 : Fin n) ≠ col from fun h ↦ h0 (congrArg Fin.val h).symm]
  rw [s1, s2, s3, sum_Icc_ite_eq _ idx₁ a₁ h₁ col, sum_Icc_ite_eq _ idx₂ a₂ h₂ col]

private lemma sum2_coordMulDiv_single {n N₁ N₂ : ℕ} [NeZero n] (c : ℕ → ℕ → ℝ) (v₁ v₂ : ℕ → ℝ)
    (idx₁ idx₂ : ℕ → Fin n) (a₁ a₂ : ℕ) (h₁ : ∀ j, 1 ≤ j → j ≤ N₁ → (idx₁ j).1 = j + a₁)
    (h₂ : ∀ k, 1 ≤ k → k ≤ N₂ → (idx₂ k).1 = k + a₂) (col : Fin n) :
    ((∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, ((c j k * v₂ k) •
      ContinuousLinearMap.proj (R := ℝ) (idx₁ j) + (c j k * v₁ j) • ContinuousLinearMap.proj
      (R := ℝ) (idx₂ k) - (c j k * v₁ j * v₂ k) • ContinuousLinearMap.proj (R := ℝ) 0) :
        (Fin n → ℝ) →L[ℝ] ℝ)) (Pi.single col 1) = (if a₁ + 1 ≤ col.1 ∧ col.1 ≤ N₁ + a₁ then
        ∑ k ∈ Finset.Icc 1 N₂, c (col.1 - a₁) k * v₂ k else 0) +
      (if a₂ + 1 ≤ col.1 ∧ col.1 ≤ N₂ + a₂ then
        ∑ j ∈ Finset.Icc 1 N₁, c j (col.1 - a₂) * v₁ j else 0) -
      (if col.1 = 0 then ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, c j k * v₁ j *
        v₂ k else 0) := by
  simp only [FunLike.coe_sum, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, c j k * v₂ k * if idx₁ j = col then 1
      else 0) = ∑ j ∈ Finset.Icc 1 N₁, if idx₁ j = col then
        ∑ k ∈ Finset.Icc 1 N₂, c j k * v₂ k else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases hj : idx₁ j = col <;> simp [hj]
  have s2 : (∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, c j k * v₁ j * if idx₂ k = col then 1
      else 0) = ∑ k ∈ Finset.Icc 1 N₂, if idx₂ k = col then
        ∑ j ∈ Finset.Icc 1 N₁, c j k * v₁ j else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : idx₂ k = col <;> simp [hk]
  have s3 : (∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, c j k * v₁ j * v₂ k * if (0 : Fin n) =
      col then 1 else 0) = if col.1 = 0 then
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, c j k * v₁ j * v₂ k else 0 := by
    by_cases h0 : col.1 = 0
    · simp [h0, show (0 : Fin n) = col from Fin.ext h0.symm]
    · simp [h0, show (0 : Fin n) ≠ col from fun h ↦ h0 (congrArg Fin.val h).symm]
  rw [s1, s2, s3, sum_Icc_ite_eq _ idx₁ a₁ h₁ col, sum_Icc_ite_eq _ idx₂ a₂ h₂ col]

private lemma hasFDerivAt_fluxRadial_row1 (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) (hr1 : row.1 = 1)
    (hV0 : consVar Nr Nt h vrm α vθm γ 0 = h)
    (hVmr : consVar Nr Nt h vrm α vθm γ (idxVr Nr Nt) = h * vrm)
    (hValpha : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nr),
      consVar Nr Nt h vrm α vθm γ ⟨j + 1, by omega⟩ = h * α j) :
    HasFDerivAt (fun W ↦ fluxRadial Nr Nt g W row)
      ((ContinuousLinearMap.proj (R := ℝ) row).comp ((Matrix.toLin (Pi.basisFun ℝ _)
        (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap))
      (consVar Nr Nt h vrm α vθm γ) := by
  let V := consVar Nr Nt h vrm α vθm γ
  have hfn : (fun W ↦ fluxRadial Nr Nt g W row) = fun W ↦ 1 * W (idxVr Nr Nt) * W (idxVr Nr Nt) /
      W 0 + (∑ j ∈ Finset.Icc 1 Nr, (2 * (j : ℝ) + 1)⁻¹ * W (idxA Nr Nt j) * W (idxA Nr Nt j) /
        W 0) + g / 2 * W 0 ^ 2 := by
    ext W; simp only [fluxRadial_apply, hr1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, idxH_def,
      consAlpha_apply]; congr 1; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj; simp only [hj', and_self, ↓reduceDIte, idxA_eq hj'.2]
    change _ = (2 * (j : ℝ) + 1)⁻¹ * W ⟨j + 1, by omega⟩ * W ⟨j + 1, by omega⟩ / W ⟨0, by omega⟩
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hd3 : HasFDerivAt (fun W : Fin (Nr + Nt + 3) → ℝ ↦ g / 2 * W 0 ^ 2)
      ((g * h) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (Nr + Nt + 3))) V := by
    refine ((((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (Nr + Nt + 3))).hasFDerivAt
      (x := V)).pow 2).const_mul (g / 2)).congr_fderiv ?_
    ext x; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; dsimp [V]; rw [hV0]
    ring
  rw [hfn]; refine (((hasFDerivAt_coord_mul_div V hV0 hh 1 (idxVr Nr Nt) (idxVr Nr Nt) hVmr hVmr
    ).fun_add (HasFDerivAt.fun_sum fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      exact hasFDerivAt_coord_mul_div V hV0 hh (2 * (j : ℝ) + 1)⁻¹ (idxA Nr Nt j) (idxA Nr Nt j)
        (idxA_eq hj'.2 ▸ hValpha j hj'.1 hj'.2)
        (idxA_eq hj'.2 ▸ hValpha j hj'.1 hj'.2))).fun_add hd3).congr_fderiv
    (clm_pi_ext_single _ _ fun col ↦ ?_)
  rw [proj_toLinear_apply]; simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, sum1_coordMulDiv_single (fun j ↦ (2 * (j : ℝ) + 1)⁻¹) α α (idxA Nr Nt)
      (idxA Nr Nt) 1 1 (fun j hj1 hjN ↦ idxA_val hj1 hjN) (fun j hj1 hjN ↦ idxA_val hj1 hjN),
    single_ite_eq, idxVr_val, Fin.val_zero, fluxJacobian_apply, hr1, ↓reduceIte]
  have hs : ∑ j ∈ Finset.Icc 1 Nr, (2 * (j : ℝ) + 1)⁻¹ * α j * α j =
      ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * (j : ℝ) + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases eq_or_ne col.1 0 with hc0 | hc0
  · simp [hc0, hs]; ring
  · rcases eq_or_ne col.1 1 with hc1 | hc1
    · simp [hc1]; ring
    · by_cases hle : col.1 ≤ Nr + 1
      · simp [hc0, hc1, hle, show 2 ≤ col.1 by omega]; ring
      · simp [hc0, hc1, hle]

private lemma hasFDerivAt_fluxRadial_rowAlpha (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) (hr0 : row.1 ≠ 0)
    (hr1 : row.1 ≠ 1) (hrNr : row.1 ≤ Nr + 1) (hV0 : consVar Nr Nt h vrm α vθm γ 0 = h)
    (hVmr : consVar Nr Nt h vrm α vθm γ (idxVr Nr Nt) = h * vrm)
    (hValpha : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nr),
      consVar Nr Nt h vrm α vθm γ ⟨j + 1, by omega⟩ = h * α j) :
    HasFDerivAt (fun W ↦ fluxRadial Nr Nt g W row)
      ((ContinuousLinearMap.proj (R := ℝ) row).comp ((Matrix.toLin (Pi.basisFun ℝ _)
        (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap))
      (consVar Nr Nt h vrm α vθm γ) := by
  let V := consVar Nr Nt h vrm α vθm γ; let i := row.1 - 1
  have hi1 : 1 ≤ i := by omega
  have hiN : i ≤ Nr := by omega
  have hfn : (fun W ↦ fluxRadial Nr Nt g W row) = fun W ↦ 2 * W (idxVr Nr Nt) * W ⟨i + 1, by
      omega⟩ / W 0 + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA i j k * W (idxA Nr Nt j)
      * W (idxA Nr Nt k) / W 0 := by
    ext W; simp only [fluxRadial_apply, hr0, hr1, hrNr, ↓reduceIte, idxH_def, consAlpha_apply]
    split_ifs <;> try (exfalso; omega)
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
      have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
      simp [hj', hk', idxA_eq hj'.2, idxA_eq hk'.2]; rfl
  rw [hfn]; refine ((hasFDerivAt_coord_mul_div V hV0 hh 2 (idxVr Nr Nt) ⟨i + 1, by omega⟩ hVmr
    (hValpha i hi1 hiN)).fun_add (HasFDerivAt.fun_sum fun j hj ↦ HasFDerivAt.fun_sum fun k hk ↦ by
      have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
      exact hasFDerivAt_coord_mul_div V hV0 hh (coeffA i j k) (idxA Nr Nt j) (idxA Nr Nt k)
        (idxA_eq hj'.2 ▸ hValpha j hj'.1 hj'.2)
        (idxA_eq hk'.2 ▸ hValpha k hk'.1 hk'.2))).congr_fderiv (clm_pi_ext_single _ _ fun col ↦ ?_)
  rw [proj_toLinear_apply]; simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, sum2_coordMulDiv_single (coeffA i) α α (idxA Nr Nt) (idxA Nr Nt) 1 1
      (fun j hj1 hjN ↦ idxA_val hj1 hjN) (fun k hk1 hkN ↦ idxA_val hk1 hkN),
    single_ite_eq, idxVr_val, Fin.val_zero, fluxJacobian_apply, hr0, hr1, hrNr, ↓reduceIte]
  rcases eq_or_ne col.1 0 with hc0 | hc0
  · simp [hc0]; dsimp [i]; ring
  · rcases eq_or_ne col.1 1 with hc1 | hc1
    · simp [hc1, show i ≠ 0 by omega]; ring
    · by_cases hle : col.1 ≤ Nr + 1
      · have hsum : (∑ k ∈ Finset.Icc 1 Nr, coeffA i (col.1 - 1) k * α k) +
            ∑ j ∈ Finset.Icc 1 Nr, coeffA i j (col.1 - 1) * α j = ∑ k ∈ Finset.Icc 1 Nr,
              (coeffA i (col.1 - 1) k + coeffA i k (col.1 - 1)) * α k := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [hc0, hc1, hle, ↓reduceIte, show 2 ≤ col.1 by omega, and_self,
          show (col.1 = i + 1) ↔ i = col.1 - 1 by omega]
        dsimp [i] at *; rw [hsum]; split_ifs <;> ring
      · simp [hc0, hc1, hle, show col.1 ≠ i + 1 by omega]

private lemma hasFDerivAt_fluxRadial_rowVt (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) (hrVt : row.1 = Nr + 2)
    (hV0 : consVar Nr Nt h vrm α vθm γ 0 = h)
    (hVmr : consVar Nr Nt h vrm α vθm γ (idxVr Nr Nt) = h * vrm)
    (hVmt : consVar Nr Nt h vrm α vθm γ (idxVt Nr Nt) = h * vθm)
    (hValpha : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nr),
      consVar Nr Nt h vrm α vθm γ ⟨j + 1, by omega⟩ = h * α j)
    (hVgamma : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nt),
      consVar Nr Nt h vrm α vθm γ ⟨Nr + 2 + j, by omega⟩ = h * γ j) :
    HasFDerivAt (fun W ↦ fluxRadial Nr Nt g W row)
      ((ContinuousLinearMap.proj (R := ℝ) row).comp ((Matrix.toLin (Pi.basisFun ℝ _)
        (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap))
      (consVar Nr Nt h vrm α vθm γ) := by
  let V := consVar Nr Nt h vrm α vθm γ
  have hfn : (fun W ↦ fluxRadial Nr Nt g W row) = fun W ↦ 1 * W (idxVr Nr Nt) * W (idxVt Nr Nt) /
      W 0 + ∑ j ∈ Finset.Icc 1 (min Nr Nt), (2 * (j : ℝ) + 1)⁻¹ * W (idxA Nr Nt j) *
      W (idxG Nr Nt j) / W 0 := by
    ext W; simp only [fluxRadial_apply, hrVt, show Nr + 2 ≠ 0 by omega, show Nr + 2 ≠ 1 by omega,
      show ¬(Nr + 2 ≤ Nr + 1) by omega, ↓reduceIte, idxH_def, consAlpha_apply, consGamma_apply]
    congr 1
    · change _ = 1 * W (idxVr Nr Nt) * W (idxVt Nr Nt) / W ⟨0, by omega⟩; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      have hj1 : j ≤ Nr := hj'.2.trans (min_le_left _ _)
      have hj2 : j ≤ Nt := hj'.2.trans (min_le_right _ _)
      simp only [hj'.1, hj1, hj2, and_self, ↓reduceDIte, idxA_eq hj1, idxG_eq hj2]
      change _ = (2 * (j : ℝ) + 1)⁻¹ * W ⟨j + 1, by omega⟩ * W ⟨Nr + 2 + j, by omega⟩ /
        W ⟨0, by omega⟩
      simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hfn]; refine ((hasFDerivAt_coord_mul_div V hV0 hh 1 (idxVr Nr Nt) (idxVt Nr Nt) hVmr
    hVmt).fun_add (HasFDerivAt.fun_sum fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      exact hasFDerivAt_coord_mul_div V hV0 hh (2 * (j : ℝ) + 1)⁻¹ (idxA Nr Nt j) (idxG Nr Nt j)
        (idxA_eq (hj'.2.trans (min_le_left _ _)) ▸ hValpha j hj'.1 (hj'.2.trans (min_le_left _ _)))
        (idxG_eq (hj'.2.trans (min_le_right _ _)) ▸
          hVgamma j hj'.1 (hj'.2.trans (min_le_right _ _))))).congr_fderiv
    (clm_pi_ext_single _ _ fun col ↦ ?_)
  rw [proj_toLinear_apply]; simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, sum1_coordMulDiv_single (fun j ↦ (2 * (j : ℝ) + 1)⁻¹) α γ (idxA Nr Nt)
      (idxG Nr Nt) 1 (Nr + 2) (fun j hj1 hjM ↦ idxA_val hj1 (hjM.trans (min_le_left _ _)))
      (fun j hj1 hjM ↦ idxG_val hj1 (hjM.trans (min_le_right _ _))),
    single_ite_eq, idxVr_val, idxVt_val, Fin.val_zero]
  conv_rhs => rw [fluxJacobian_apply, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]
  have hs : ∑ j ∈ Finset.Icc 1 (min Nr Nt), (2 * (j : ℝ) + 1)⁻¹ * α j * γ j =
      ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases eq_or_ne col.1 0 with hc0 | hc0
  · simp [hc0, hs]; ring
  · rcases eq_or_ne col.1 1 with hc1 | hc1
    · simp [hc1]
    · by_cases hle : col.1 ≤ Nr + 1
      · have hiff : (2 ≤ col.1 ∧ col.1 ≤ min Nr Nt + 1) ↔ col.1 - 1 ≤ Nt := by omega
        simp only [hc0, hc1, hle, show ¬(Nr + 3 ≤ col.1 ∧ col.1 ≤ min Nr Nt + (Nr + 2)) by omega,
          show col.1 ≠ Nr + 2 by omega, hiff, ↓reduceIte]; split_ifs <;> ring
      · by_cases hvt : col.1 = Nr + 2
        · simp [hvt, show ¬(Nr + 2 ≤ Nr + 1) by omega]
        · have hiff : (Nr + 3 ≤ col.1 ∧ col.1 ≤ min Nr Nt + (Nr + 2)) ↔
              col.1 - (Nr + 2) ≤ Nr := by omega
          simp only [hc0, hc1, hle, hvt, show ¬(2 ≤ col.1 ∧ col.1 ≤ min Nr Nt + 1) by omega,
            hiff, ↓reduceIte]; split_ifs <;> ring

private lemma hasFDerivAt_fluxRadial_rowGamma (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) (hr : Nr + 3 ≤ row.1)
    (hV0 : consVar Nr Nt h vrm α vθm γ 0 = h)
    (hVmr : consVar Nr Nt h vrm α vθm γ (idxVr Nr Nt) = h * vrm)
    (hVmt : consVar Nr Nt h vrm α vθm γ (idxVt Nr Nt) = h * vθm)
    (hValpha : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nr),
      consVar Nr Nt h vrm α vθm γ ⟨j + 1, by omega⟩ = h * α j)
    (hVgamma : ∀ j (_ : 1 ≤ j) (_ : j ≤ Nt),
      consVar Nr Nt h vrm α vθm γ ⟨Nr + 2 + j, by omega⟩ = h * γ j) :
    HasFDerivAt (fun W ↦ fluxRadial Nr Nt g W row)
      ((ContinuousLinearMap.proj (R := ℝ) row).comp ((Matrix.toLin (Pi.basisFun ℝ _)
        (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap))
      (consVar Nr Nt h vrm α vθm γ) := by
  let V := consVar Nr Nt h vrm α vθm γ; let i := row.1 - (Nr + 2)
  have hi1 : 1 ≤ i := by omega
  have hiN : i ≤ Nt := by omega
  have hfn : (fun W ↦ fluxRadial Nr Nt g W row) = fun W ↦ 1 * W (idxVr Nr Nt) * W ⟨Nr + 2 + i, by
      omega⟩ / W 0 + (if i ≤ Nr then 1 * W (idxVt Nr Nt) * W (idxA Nr Nt i) / W 0 else 0) +
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * W (idxA Nr Nt j) *
        W (idxG Nr Nt k) / W 0 := by
    ext W
    have hca : consAlpha Nr Nt W i = if i ≤ Nr then W (idxA Nr Nt i) else 0 := by
      by_cases hN : i ≤ Nr <;> simp [consAlpha_apply, hi1, hN, idxA_eq]
    have hcg : consGamma Nr Nt W i = W ⟨Nr + 2 + i, by omega⟩ := by
      simp [consGamma_apply, hi1, hiN]
    simp only [fluxRadial_apply, show row.1 ≠ 0 by omega, show row.1 ≠ 1 by omega,
      show ¬row.1 ≤ Nr + 1 by omega, show row.1 ≠ Nr + 2 by omega, ↓reduceIte, idxH_def]
    have hs : ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * consAlpha Nr Nt W j *
        consGamma Nr Nt W k / W ⟨0, by omega⟩ = ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
          coeffA i j k * W (idxA Nr Nt j) * W (idxG Nr Nt k) / W ⟨0, by omega⟩ :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
        have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
        simp [consAlpha_apply, consGamma_apply, hj', hk', idxA_eq hj'.2, idxG_eq hk'.2]
    change (W (idxVr Nr Nt) * consGamma Nr Nt W i + W (idxVt Nr Nt) * consAlpha Nr Nt W i) /
      W ⟨0, by omega⟩ + _ = _
    rw [hca, hcg, hs, show (⟨0, by omega⟩ : Fin (Nr + Nt + 3)) = 0 from rfl]
    by_cases hN : i ≤ Nr
    · simp only [hN, ↓reduceIte, div_eq_mul_inv]; ring
    · simp only [hN, ↓reduceIte, div_eq_mul_inv]; ring
  have hd2 : HasFDerivAt (fun W : Fin (Nr + Nt + 3) → ℝ ↦ if i ≤ Nr then 1 * W (idxVt Nr Nt) *
      W (idxA Nr Nt i) / W 0 else 0) (if i ≤ Nr then (1 * α i) • ContinuousLinearMap.proj (R := ℝ)
        (idxVt Nr Nt) + (1 * vθm) • ContinuousLinearMap.proj (R := ℝ) (idxA Nr Nt i) -
        (1 * vθm * α i) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (Nr + Nt + 3))
      else (0 : (Fin (Nr + Nt + 3) → ℝ) →L[ℝ] ℝ)) V := by
    by_cases hiNr : i ≤ Nr
    · simp only [hiNr, ↓reduceIte]; exact hasFDerivAt_coord_mul_div V hV0 hh 1 (idxVt Nr Nt)
        (idxA Nr Nt i) hVmt (idxA_eq hiNr ▸ hValpha i hi1 hiNr)
    · simp only [hiNr, ↓reduceIte]; exact hasFDerivAt_const _ _
  rw [hfn]; refine (((hasFDerivAt_coord_mul_div V hV0 hh 1 (idxVr Nr Nt) ⟨Nr + 2 + i, by omega⟩
    hVmr (hVgamma i hi1 hiN)).fun_add hd2).fun_add (HasFDerivAt.fun_sum fun j hj ↦
      HasFDerivAt.fun_sum fun k hk ↦ by
        have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
        exact hasFDerivAt_coord_mul_div V hV0 hh (coeffA i j k) (idxA Nr Nt j) (idxG Nr Nt k)
          (idxA_eq hj'.2 ▸ hValpha j hj'.1 hj'.2)
          (idxG_eq hk'.2 ▸ hVgamma k hk'.1 hk'.2))).congr_fderiv
    (clm_pi_ext_single _ _ fun col ↦ ?_)
  rw [proj_toLinear_apply]
  have hhd2 : ((if i ≤ Nr then (1 * α i) • ContinuousLinearMap.proj (R := ℝ) (idxVt Nr Nt) +
        (1 * vθm) • ContinuousLinearMap.proj (R := ℝ) (idxA Nr Nt i) -
        (1 * vθm * α i) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (Nr + Nt + 3))
      else (0 : (Fin (Nr + Nt + 3) → ℝ) →L[ℝ] ℝ)) (Pi.single col 1)) =
      if i ≤ Nr then (if col.1 = Nr + 2 then α i else 0) +
        (if col.1 = i + 1 then vθm else 0) - (if col.1 = 0 then vθm * α i else 0) else 0 := by
    by_cases hiNr : i ≤ Nr
    · simp only [hiNr, ↓reduceIte, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply, single_ite_eq, idxVt_val, idxA_val hi1 hiNr, Fin.val_zero, one_mul]; rfl
    · simp [hiNr]
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hhd2]; simp only [Pi.single_apply, single_ite_eq, idxVr_val, Fin.val_zero,
    sum2_coordMulDiv_single (coeffA i) α γ (idxA Nr Nt) (idxG Nr Nt) 1 (Nr + 2)
      (fun j hj1 hjN ↦ idxA_val hj1 hjN) (fun k hk1 hkN ↦ idxG_val hk1 hkN),
    fluxJacobian_apply, show row.1 ≠ 0 by omega, show row.1 ≠ 1 by omega,
    show ¬row.1 ≤ Nr + 1 by omega, show row.1 ≠ Nr + 2 by omega, ↓reduceIte]
  rcases eq_or_ne col.1 0 with hc0 | hc0
  · simp only [hc0, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ Nr + 2 by omega,
      show ¬(2 ≤ 0 ∧ 0 ≤ Nr + 1) by omega, show ¬(Nr + 3 ≤ 0 ∧ 0 ≤ Nt + (Nr + 2)) by omega]
    dsimp [i]; split_ifs <;> first | omega | ring
  · rcases eq_or_ne col.1 1 with hc1 | hc1
    · simp only [hc1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ Nr + 2 by omega,
        show ¬(2 ≤ 1 ∧ 1 ≤ Nr + 1) by omega, show ¬(Nr + 3 ≤ 1 ∧ 1 ≤ Nt + (Nr + 2)) by omega]
      dsimp [i]; split_ifs <;> first | omega | ring
    · by_cases hle : col.1 ≤ Nr + 1
      · simp only [hc0, hc1, hle, ↓reduceIte, show col.1 ≠ Nr + 2 + i by omega,
          show col.1 ≠ Nr + 2 by omega, show 2 ≤ col.1 by omega, and_self,
          show ¬(Nr + 3 ≤ col.1 ∧ col.1 ≤ Nt + (Nr + 2)) by omega,
          show (col.1 = i + 1) ↔ i = col.1 - 1 by omega]
        dsimp [i]; split_ifs <;> first | omega | ring
      · by_cases hvt : col.1 = Nr + 2
        · simp only [hvt, ↓reduceIte, show Nr + 2 ≠ 1 by omega, show Nr + 2 ≠ 0 by omega,
            show Nr + 2 ≠ Nr + 2 + i by omega, show ¬(Nr + 2 ≤ Nr + 1) by omega,
            show ¬(Nr + 3 ≤ Nr + 2 ∧ Nr + 2 ≤ Nt + (Nr + 2)) by omega]
          dsimp [i]; split_ifs <;> first | omega | ring
        · simp only [hc0, hc1, hle, hvt, ↓reduceIte,
            show (col.1 = Nr + 2 + i) ↔ i = col.1 - (Nr + 2) by omega,
            show Nr + 3 ≤ col.1 ∧ col.1 ≤ Nt + (Nr + 2) by omega, and_self, and_false]
          dsimp [i]; split_ifs <;> first | omega | ring

/-- Fréchet differentiability of `fluxRadial` at `V = consVar Nr Nt h vrm α vθm γ` when `h ≠ 0`,
with derivative given by `fluxJacobian`. -/
theorem hasFDerivAt_fluxRadial (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    HasFDerivAt (fluxRadial Nr Nt g)
      ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)
        (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap)
      (consVar Nr Nt h vrm α vθm γ) := by
  have hV0 : consVar Nr Nt h vrm α vθm γ 0 = h := by
    simpa [idxH_def] using consVar_idxH Nr Nt h vrm α vθm γ
  have hVmr := consVar_idxVr Nr Nt h vrm α vθm γ
  have hVmt := consVar_idxVt Nr Nt h vrm α vθm γ
  have hValpha (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nr) :
      consVar Nr Nt h vrm α vθm γ ⟨j + 1, by omega⟩ = h * α j := by
    simpa [idxAlpha_def] using consVar_idxAlpha Nr Nt j hj1 hjN h vrm α vθm γ
  have hVgamma (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ Nt) :
      consVar Nr Nt h vrm α vθm γ ⟨Nr + 2 + j, by omega⟩ = h * γ j := by
    simpa [idxGamma_def] using consVar_idxGamma Nr Nt j hj1 hjN h vrm α vθm γ
  rw [toLin_clm_eq_pi, hasFDerivAt_pi]; intro row
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · refine ((ContinuousLinearMap.proj (R := ℝ) (idxVr Nr Nt)).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun W ↦ by simp [fluxRadial_apply, hr0])).congr_fderiv
      (clm_pi_ext_single _ _ fun col ↦ ?_)
    rw [proj_toLinear_apply]; have hr : row = 0 := Fin.ext hr0; subst hr
    simp [fluxJacobian_apply, idxVr_def, Pi.single_apply,
      show ((1 : Fin (Nr + Nt + 3)) = col) ↔ col.1 = 1 from by simp [Fin.ext_iff, eq_comm]]
  · rcases eq_or_ne row.1 1 with hr1 | hr1
    · exact hasFDerivAt_fluxRadial_row1 Nr Nt hh g vrm α vθm γ row hr1 hV0 hVmr hValpha
    · by_cases hrNr : row.1 ≤ Nr + 1
      · exact hasFDerivAt_fluxRadial_rowAlpha Nr Nt hh g vrm α vθm γ row hr0 hr1 hrNr
          hV0 hVmr hValpha
      · by_cases hrVt : row.1 = Nr + 2
        · exact hasFDerivAt_fluxRadial_rowVt Nr Nt hh g vrm α vθm γ row hrVt
            hV0 hVmr hVmt hValpha hVgamma
        · exact hasFDerivAt_fluxRadial_rowGamma Nr Nt hh g vrm α vθm γ row (by omega)
            hV0 hVmr hVmt hValpha hVgamma

/-- Exact ASWME system matrix identity
$\mathrm{toMatrix}(D F_r(V)) - Q_r = A_A^{(N_r, N_\theta)}$ for `h ≠ 0`. -/
theorem toMatrix_fderiv_fluxRadial_sub_nonconsMatQ (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fderiv ℝ (fluxRadial Nr Nt g)
      (consVar Nr Nt h vrm α vθm γ)) - nonconsMatQ Nr Nt vrm α vθm γ =
      aswmeMatrix Nr Nt h g vrm α vθm γ := by
  have hf := (hasFDerivAt_fluxRadial Nr Nt hh g vrm α vθm γ).fderiv
  have hl : ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h
      )).toContinuousLinearMap : (Fin (Nr + Nt + 3) → ℝ) →ₗ[ℝ] (Fin (Nr + Nt + 3) → ℝ)) =
      Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h) := rfl
  rw [hf, hl, LinearMap.toMatrix_toLin]; rfl

/-- Upper-right block of `aswmeMatrix` vanishes: radial equations do not depend on angular
moments. -/
theorem aswmeMatrix_upperRight_zero (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    {row col : Fin (Nr + Nt + 3)} (hrow : row.1 ≤ Nr + 1) (hcol : Nr + 2 ≤ col.1) :
    aswmeMatrix Nr Nt h g vrm α vθm γ row col = 0 := by
  simp only [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  split_ifs <;> first | omega | norm_num

-- ## 4. Axisymmetric $\theta$-invariance reduction

/-- Under axisymmetry ($\theta$-invariance), the angular Fréchet derivative vanishes identically. -/
theorem fderiv_theta_eq_zero_of_axisymmetric {n : ℕ}
    {V : ℝ × ℝ × ℝ → Fin n → ℝ} (haxi : ∀ t r θ, V (t, r, θ) = V (t, r, 0)) (t r θ : ℝ) :
    fderiv ℝ (fun θ' ↦ V (t, r, θ')) θ 1 = 0 := by
  have hconst : (fun θ' ↦ V (t, r, θ')) = fun _ ↦ V (t, r, 0) := funext fun θ' ↦ haxi t r θ'
  rw [hconst, (hasFDerivAt_const (V (t, r, 0)) θ).fderiv]; rfl

/-- Reduction of the full cylindrical PDE system
$\partial_t V + A_r \partial_r V + A_\theta \frac{1}{r} \partial_\theta V = G + S$ to the
quasi-1D axisymmetric system under $\theta$-invariance. -/
theorem cylindrical_system_reduces_of_axisymmetric {n : ℕ}
    {V : ℝ × ℝ × ℝ → Fin n → ℝ} (haxi : ∀ t r θ, V (t, r, θ) = V (t, r, 0))
    (Ar Aθ : Matrix (Fin n) (Fin n) ℝ) (GS : Fin n → ℝ) (t r θ : ℝ) :
    fderiv ℝ (fun t' ↦ V (t', r, θ)) t 1 + Ar *ᵥ fderiv ℝ (fun r' ↦ V (t, r', θ)) r 1 +
        Aθ *ᵥ ((1 / r) • fderiv ℝ (fun θ' ↦ V (t, r, θ')) θ 1) = GS ↔
      fderiv ℝ (fun t' ↦ V (t', r, θ)) t 1 + Ar *ᵥ fderiv ℝ (fun r' ↦ V (t, r', θ)) r 1 = GS := by
  rw [fderiv_theta_eq_zero_of_axisymmetric haxi t r θ, smul_zero, Matrix.mulVec_zero, add_zero]

/-- Specialization of the axisymmetric reduction to `aswmeMatrix`, `forcingVecG`, and `sourceVecS`.
-/
theorem cylindrical_aswme_reduces_of_axisymmetric (Nr Nt : ℕ)
    {V : ℝ × ℝ × ℝ → Fin (Nr + Nt + 3) → ℝ} (haxi : ∀ t r θ, V (t, r, θ) = V (t, r, 0))
    (r g ν lam h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (Aθ : Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ) (t θ : ℝ) :
    fderiv ℝ (fun t' ↦ V (t', r, θ)) t 1 + aswmeMatrix Nr Nt h g vrm α vθm γ *ᵥ fderiv ℝ
      (fun r' ↦ V (t, r', θ)) r 1 + Aθ *ᵥ ((1 / r) • fderiv ℝ (fun θ' ↦ V (t, r, θ')) θ 1) =
      (fun row ↦ (1 / r) * forcingVecG Nr Nt h vrm α vθm γ row) +
        sourceVecS Nr Nt ν lam h vrm α vθm γ ↔
      fderiv ℝ (fun t' ↦ V (t', r, θ)) t 1 + aswmeMatrix Nr Nt h g vrm α vθm γ *ᵥ fderiv ℝ
        (fun r' ↦ V (t, r', θ)) r 1 = (fun row ↦ (1 / r) * forcingVecG Nr Nt h vrm α vθm γ row)
        + sourceVecS Nr Nt ν lam h vrm α vθm γ :=
  cylindrical_system_reduces_of_axisymmetric haxi (aswmeMatrix Nr Nt h g vrm α vθm γ) Aθ _ t r θ

-- ## 5. Primitive variables, primitive Jacobian, and chain-rule similarity

/-- Primitive variable vector. -/
def primVec (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Fin (Nr + Nt + 3) → ℝ := fun k ↦ if k.1 = 0 then h else if k.1 = 1 then vrm else if k.1 ≤
  Nr + 1 then α (k.1 - 1) else if k.1 = Nr + 2 then vθm else γ (k.1 - (Nr + 2))
lemma primVec_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    primVec Nr Nt h vrm α vθm γ = fun k ↦ if k.1 = 0 then h else if k.1 = 1 then vrm
      else if k.1 ≤ Nr + 1 then α (k.1 - 1) else if k.1 = Nr + 2 then vθm
      else γ (k.1 - (Nr + 2)) := rfl
@[grind =] lemma primVec_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (k : Fin (Nr + Nt + 3)) : primVec Nr Nt h vrm α vθm γ k =
      if k.1 = 0 then h else if k.1 = 1 then vrm else if k.1 ≤ Nr + 1 then α (k.1 - 1)
      else if k.1 = Nr + 2 then vθm else γ (k.1 - (Nr + 2)) := rfl

/-- Primitive-to-conservative map $W \mapsto (W_0, W_0 W_1, \dots, W_0 W_{n-1})$. -/
def consVarOfVec (Nr Nt : ℕ) (W : Fin (Nr + Nt + 3) → ℝ) : Fin (Nr + Nt + 3) → ℝ :=
  fun k ↦ if k.1 = 0 then W k else W ⟨0, by omega⟩ * W k
lemma consVarOfVec_def (Nr Nt : ℕ) (W : Fin (Nr + Nt + 3) → ℝ) :
    consVarOfVec Nr Nt W = fun k ↦ if k.1 = 0 then W k else W ⟨0, by omega⟩ * W k := rfl
@[grind =] lemma consVarOfVec_apply (Nr Nt : ℕ) (W : Fin (Nr + Nt + 3) → ℝ)
    (k : Fin (Nr + Nt + 3)) :
    consVarOfVec Nr Nt W k = if k.1 = 0 then W k else W ⟨0, by omega⟩ * W k := rfl

/-- Evaluating `consVarOfVec` on `primVec` yields `consVar`. -/
theorem consVarOfVec_primVec (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    consVarOfVec Nr Nt (primVec Nr Nt h vrm α vθm γ) = consVar Nr Nt h vrm α vθm γ := by
  ext k; simp only [consVarOfVec_apply, primVec_apply, consVar_apply]; split_ifs <;> rfl

/-- Jacobian $\frac{\partial V_{\mathrm{cons}}}{\partial V_{\mathrm{prim}}}$. -/
def primJacobian (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 0 then 1 else 0
    else if col.1 = 0 then primVec Nr Nt h vrm α vθm γ row else if row = col then h else 0
lemma primJacobian_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    primJacobian Nr Nt h vrm α vθm γ = Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 0 then 1
      else 0 else if col.1 = 0 then primVec Nr Nt h vrm α vθm γ row else if row = col then h else 0
      := rfl
@[grind =] lemma primJacobian_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin (Nr + Nt + 3)) : primJacobian Nr Nt h vrm α vθm γ row col =
      if row.1 = 0 then if col.1 = 0 then 1 else 0
      else if col.1 = 0 then primVec Nr Nt h vrm α vθm γ row else if row = col then h else 0 := rfl

/-- Explicit inverse $(\partial V_{\mathrm{cons}}/\partial V_{\mathrm{prim}})^{-1}$ for
$h \neq 0$. -/
def primJacobianInv (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Matrix (Fin (Nr + Nt + 3)) (Fin (Nr + Nt + 3)) ℝ :=
  Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 0 then 1 else 0
    else if col.1 = 0 then -(primVec Nr Nt h vrm α vθm γ row) / h else if row = col then h⁻¹ else 0
lemma primJacobianInv_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    primJacobianInv Nr Nt h vrm α vθm γ = Matrix.of fun row col ↦ if row.1 = 0 then if col.1 = 0
      then 1 else 0 else if col.1 = 0 then -(primVec Nr Nt h vrm α vθm γ row) / h else if row = col
      then h⁻¹ else 0 := rfl
@[grind =] lemma primJacobianInv_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin (Nr + Nt + 3)) : primJacobianInv Nr Nt h vrm α vθm γ row col =
      if row.1 = 0 then if col.1 = 0 then 1 else 0 else if col.1 = 0 then
        -(primVec Nr Nt h vrm α vθm γ row) / h else if row = col then h⁻¹ else 0 := rfl

/-- Fréchet differentiability of `consVarOfVec` at `primVec`, with derivative `primJacobian`. -/
theorem hasFDerivAt_consVarOfVec (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    HasFDerivAt (consVarOfVec Nr Nt)
      ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)
        (primJacobian Nr Nt h vrm α vθm γ)).toContinuousLinearMap)
      (primVec Nr Nt h vrm α vθm γ) := by
  let W := primVec Nr Nt h vrm α vθm γ
  have hW0 : W 0 = h := by simp [W, primVec_apply]
  rw [toLin_clm_eq_pi, hasFDerivAt_pi]; intro row
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · refine ((ContinuousLinearMap.proj (R := ℝ) row).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun U ↦ by simp [consVarOfVec_apply, hr0])).congr_fderiv
      (clm_pi_ext_single _ _ fun col ↦ ?_)
    rw [proj_toLinear_apply]; have hr : row = 0 := Fin.ext hr0; subst hr
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, primJacobian_apply,
      Fin.val_zero, ↓reduceIte]
    by_cases hc0 : col.1 = 0
    · have hc : col = 0 := Fin.ext hc0; subst hc; simp
    · simp [hc0, show (0 : Fin (Nr + Nt + 3)) ≠ col from fun h ↦ hc0 (congrArg Fin.val h).symm]
  · have hfn : (fun U ↦ consVarOfVec Nr Nt U row) = fun U ↦ U 0 * U row := by
      ext U; simp [consVarOfVec_apply, hr0]
    rw [hfn]; refine (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (Nr + Nt + 3))).hasFDerivAt
      (x := W)).fun_mul ((ContinuousLinearMap.proj (R := ℝ) row).hasFDerivAt
        (x := W))).congr_fderiv (clm_pi_ext_single _ _ fun col ↦ ?_)
    rw [proj_toLinear_apply]; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
      primJacobian_apply, hr0, ↓reduceIte, hW0]
    by_cases hc0 : col.1 = 0
    · have hc : col = 0 := Fin.ext hc0; subst hc
      simp [show row ≠ 0 from fun h ↦ hr0 (congrArg Fin.val h)]; rfl
    · have h0c : (0 : Fin (Nr + Nt + 3)) ≠ col := fun h ↦ hc0 (congrArg Fin.val h).symm
      by_cases hrc : row = col <;> simp [hc0, h0c, hrc]

private lemma col0_diag_mul_inv {n : ℕ} [NeZero n] (u : Fin n → ℝ) {a b : ℝ} (hab : a * b = 1) :
    (Matrix.of fun r c : Fin n ↦ if r.1 = 0 then if c.1 = 0 then 1 else 0 else if c.1 = 0 then u r
      else if r = c then a else 0) * (Matrix.of fun r c : Fin n ↦ if r.1 = 0 then if c.1 = 0 then
      1 else 0 else if c.1 = 0 then -(u r) * b else if r = c then b else 0) = 1 := by
  ext r c; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases hr0 : r.1 = 0
  · have hr : r = 0 := Fin.ext hr0; subst hr
    rw [Finset.sum_eq_single (0 : Fin n) (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd
      (Finset.mem_univ _) h)]; simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, one_mul]
    by_cases hc0 : c.1 = 0
    · have hc : c = 0 := Fin.ext hc0; subst hc; simp
    · simp [hc0, show (0 : Fin n) ≠ c from fun h ↦ hc0 (congrArg Fin.val h).symm]
  · rw [Finset.sum_eq_add (0 : Fin n) r (fun h0 ↦ hr0 (congrArg Fin.val h0.symm)) (fun k _ hk ↦
      by simp [Ne.symm hk.2, show k ≠ 0 from hk.1]) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [Matrix.of_apply, hr0, ↓reduceIte,
      Fin.val_zero]; by_cases hc0 : c.1 = 0
    · have hrc : r ≠ c := fun h ↦ hr0 (hc0 ▸ congrArg Fin.val h)
      simp only [hc0, hrc, ↓reduceIte]; linear_combination -u r * hab
    · by_cases hrc : r = c <;> simp [hc0, hrc, hab]

/-- Right inverse identity `primJacobian * primJacobianInv = 1` for `h ≠ 0`. -/
theorem primJacobian_mul_inv (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) : primJacobian Nr Nt h vrm α vθm γ * primJacobianInv Nr Nt h vrm α vθm γ = 1 := by
  have hinv : primJacobianInv Nr Nt h vrm α vθm γ = Matrix.of fun r c ↦ if r.1 = 0 then if c.1 = 0
      then 1 else 0 else if c.1 = 0 then -(primVec Nr Nt h vrm α vθm γ r) * h⁻¹ else if r = c then
      h⁻¹ else 0 := by ext r c; simp [primJacobianInv_apply, div_eq_mul_inv]
  rw [primJacobian_def, hinv]; exact col0_diag_mul_inv _ (mul_inv_cancel₀ hh)

/-- Left inverse identity `primJacobianInv * primJacobian = 1` for `h ≠ 0`. -/
theorem inv_mul_primJacobian (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) : primJacobianInv Nr Nt h vrm α vθm γ * primJacobian Nr Nt h vrm α vθm γ = 1 := by
  have h2 : primJacobian Nr Nt h vrm α vθm γ = Matrix.of fun r c ↦ if r.1 = 0 then if c.1 = 0 then
      1 else 0 else if c.1 = 0 then -(-(primVec Nr Nt h vrm α vθm γ r / h)) * h else if r = c then
      h else 0 := by
    ext r c; simp only [primJacobian_apply, Matrix.of_apply]; split_ifs <;> try rfl
    field_simp [hh]
  rw [primJacobianInv_def, h2]; convert col0_diag_mul_inv
    (fun r ↦ -(primVec Nr Nt h vrm α vθm γ r / h)) (inv_mul_cancel₀ hh) using 2
  ext r c; simp only [Matrix.of_apply]; split_ifs <;> simp [neg_div]

/-- Chain-rule matrix identity for `fluxRadial ∘ consVarOfVec` evaluated at `primVec`. -/
theorem fderiv_fluxRadial_comp_consVarOfVec (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0) (g vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fderiv ℝ (fun W ↦ fluxRadial Nr Nt g
      (consVarOfVec Nr Nt W)) (primVec Nr Nt h vrm α vθm γ)) = fluxJacobian Nr Nt g vrm α vθm γ h *
      primJacobian Nr Nt h vrm α vθm γ := by
  have hf : HasFDerivAt (fluxRadial Nr Nt g) ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)
      (fluxJacobian Nr Nt g vrm α vθm γ h)).toContinuousLinearMap) (consVarOfVec Nr Nt
      (primVec Nr Nt h vrm α vθm γ)) := by
    rw [consVarOfVec_primVec]; exact hasFDerivAt_fluxRadial Nr Nt hh g vrm α vθm γ
  have hcomp := hf.comp (primVec Nr Nt h vrm α vθm γ) (hasFDerivAt_consVarOfVec Nr Nt h vrm α vθm γ)
  have hl : (((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fluxJacobian Nr Nt g vrm α vθm γ h
      )).toContinuousLinearMap.comp ((Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)
      (primJacobian Nr Nt h vrm α vθm γ)).toContinuousLinearMap) : (Fin (Nr + Nt + 3) → ℝ) →L[ℝ]
      (Fin (Nr + Nt + 3) → ℝ)) : (Fin (Nr + Nt + 3) → ℝ) →ₗ[ℝ] (Fin (Nr + Nt + 3) → ℝ)) =
      Matrix.toLin (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)
        (fluxJacobian Nr Nt g vrm α vθm γ h * primJacobian Nr Nt h vrm α vθm γ) := by
    rw [Matrix.toLin_mul (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)]; ext x; rfl
  rw [show (fun W ↦ fluxRadial Nr Nt g (consVarOfVec Nr Nt W)) =
    fluxRadial Nr Nt g ∘ consVarOfVec Nr Nt from rfl, hcomp.fderiv, hl, LinearMap.toMatrix_toLin]

/-- Similarity relation expressing the primitive-variable system matrix
`primJacobianInv * aswmeMatrix * primJacobian` via the chain rule
`fderiv_fluxRadial_comp_consVarOfVec` and the non-conservative matrix `nonconsMatQ`. -/
theorem primJacobianInv_mul_aswmeMatrix_mul_primJacobian (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    primJacobianInv Nr Nt h vrm α vθm γ * aswmeMatrix Nr Nt h g vrm α vθm γ *
        primJacobian Nr Nt h vrm α vθm γ = primJacobianInv Nr Nt h vrm α vθm γ *
        LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (fderiv ℝ (fun W ↦ fluxRadial Nr Nt
        g (consVarOfVec Nr Nt W)) (primVec Nr Nt h vrm α vθm γ)) - primJacobianInv Nr Nt h vrm α
        vθm γ * nonconsMatQ Nr Nt vrm α vθm γ * primJacobian Nr Nt h vrm α vθm γ := by
  rw [fderiv_fluxRadial_comp_consVarOfVec Nr Nt hh g vrm α vθm γ, aswmeMatrix_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]

/-- Inverse similarity recovering `aswmeMatrix` from the primitive-variable system matrix. -/
theorem primJacobian_mul_primJacobianInv_conj_aswmeMatrix (Nr Nt : ℕ) {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    primJacobian Nr Nt h vrm α vθm γ * (primJacobianInv Nr Nt h vrm α vθm γ *
      aswmeMatrix Nr Nt h g vrm α vθm γ * primJacobian Nr Nt h vrm α vθm γ) *
      primJacobianInv Nr Nt h vrm α vθm γ = aswmeMatrix Nr Nt h g vrm α vθm γ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, primJacobian_mul_inv Nr Nt hh, Matrix.one_mul,
    Matrix.mul_assoc, primJacobian_mul_inv Nr Nt hh, Matrix.mul_one]

end Papers.arxiv_2302_07952
