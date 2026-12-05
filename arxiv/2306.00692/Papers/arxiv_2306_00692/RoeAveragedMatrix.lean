module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RoeSolver
public import Papers.arxiv_2306_00692.JacobianMatrix
public import Papers.arxiv_2306_00692.RoeParameterization

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Roe-Averaged Jacobian Matrix, Characteristic Structure, and Toro Properties (A) & (B)

Formalization of the Roe-averaged speeds, pressures, Jacobian matrix, averaged eigenstructure,
and Toro's hyperbolicity and diagonal-consistency criteria for the two-class non-lane-based
Aw–Rascle traffic flow model from Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous
Vehicular Traffic: Using Proportional Densities* (`arXiv:2306.00692v1`,
`Manu1ArXivSubmission.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Roe-averaged pressures and speeds**: definitions `roeAvgMotoPressure`, `roeAvgCarPressure`,
   `roeAvgMotoSpeed`, `roeAvgCarSpeed`, positivity on `arPosCone`, diagonal consistency, and
   explicit square-root ratio identities for both vehicle classes.
2. **Roe-averaged matrix and factorization**: `paperRoeMatrix` and exact factorization
   `roeCMatrix_mul_roeBInvMatrix_eq_paperRoeMatrix` showing
   $\overline{C}(\overline{Z}) \overline{B}(\overline{Z})^{-1} = \overline{A}(U_l, U_r)$ on
   `arPosCone`.
3. **Averaged eigenstructure and Toro Properties (A) & (B)**: `paperRoeEigenvalue`,
   `paperRoeRightEigenvector`, biorthogonal left eigenvectors `paperRoeLeftEigenvector`, right
   eigenpairs, linear independence, spectral reconstruction `paperRoeMatrix_eq_roeSpectralMatrix`,
   Toro hyperbolicity `isHyperbolicRoeMatrix_paperRoeMatrix`, diagonal agreement
   `paperRoeMatrix_self`, Toro consistency `isConsistentRoeMatrix_paperRoeMatrix`, and
   monotone-sorted eigenvalue permutation `exists_perm_monotone_paperRoeEigenvalue`.

## Main declarations

- `Papers.arxiv_2306_00692.roeAvgMotoPressure`,
  `Papers.arxiv_2306_00692.roeAvgCarPressure`,
  `Papers.arxiv_2306_00692.roeAvgMotoSpeed`,
  `Papers.arxiv_2306_00692.roeAvgCarSpeed`,
  `Papers.arxiv_2306_00692.roeAvgMotoSpeed_add_pressure_eq`,
  `Papers.arxiv_2306_00692.roeAvgCarSpeed_add_pressure_eq`.
- `Papers.arxiv_2306_00692.paperRoeMatrix`,
  `Papers.arxiv_2306_00692.roeCMatrix_mul_roeBInvMatrix_eq_paperRoeMatrix`.
- `Papers.arxiv_2306_00692.paperRoeEigenvalue`,
  `Papers.arxiv_2306_00692.paperRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.paperRoeLeftEigenvector`,
  `Papers.arxiv_2306_00692.isRightEigenpair_paperRoeMatrix`,
  `Papers.arxiv_2306_00692.paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.linearIndependent_paperRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.paperRoeMatrix_eq_roeSpectralMatrix`,
  `Papers.arxiv_2306_00692.isHyperbolicRoeMatrix_paperRoeMatrix`,
  `Papers.arxiv_2306_00692.paperRoeMatrix_self`,
  `Papers.arxiv_2306_00692.isConsistentRoeMatrix_paperRoeMatrix`,
  `Papers.arxiv_2306_00692.exists_perm_monotone_paperRoeEigenvalue`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: lines 481–534 and 589–594
  (equations `\label{RoeMatrix}`, Theorem `\label{RoeMatrixTheorem}`).

## Formalization Notes

None for the definitions, matrix factorization, and Properties (A) and (B) proved here. (Row 4 of
$e^{-1}$ in lines 590–593 of `Manu1ArXivSubmission.tex` omits the subscript on $\gamma_c$,
repaired here in `paperRoeLeftEigenvector`.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open NumericalAnalysis.FiniteVolume PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### 1. Roe-Averaged Pressures and Speeds -/

/-- Roe-averaged motorcycle anticipation pressure
$\overline{p}_m = \psi_m^{\gamma_m} \overline{\alpha}_1^{2\gamma_m}$ built from the midpoint
parameter average `roeParamAvg`. -/
noncomputable def roeAvgMotoPressure (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : ℝ :=
  psiMoto cfg ^ cfg.gammaMoto * roeParamAvg Ul Ur 0 ^ (2 * cfg.gammaMoto)

/-- Roe-averaged car anticipation pressure
$\overline{p}_c = \psi_c^{\gamma_c} \overline{\alpha}_2^{2\gamma_c}$ built from the midpoint
parameter average `roeParamAvg`. -/
noncomputable def roeAvgCarPressure (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : ℝ :=
  psiCar cfg ^ cfg.gammaCar * roeParamAvg Ul Ur 2 ^ (2 * cfg.gammaCar)

/-- Roe-averaged motorcycle velocity
$\overline{v}_m = \overline{\beta}_1 / \overline{\alpha}_1 - \overline{p}_m$. -/
noncomputable def roeAvgMotoSpeed (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : ℝ :=
  roeParamAvg Ul Ur 1 / roeParamAvg Ul Ur 0 - roeAvgMotoPressure cfg Ul Ur

/-- Roe-averaged car velocity
$\overline{v}_c = \overline{\beta}_2 / \overline{\alpha}_2 - \overline{p}_c$. -/
noncomputable def roeAvgCarSpeed (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : ℝ :=
  roeParamAvg Ul Ur 3 / roeParamAvg Ul Ur 2 - roeAvgCarPressure cfg Ul Ur

/-- Defining formula for `roeAvgMotoPressure`. -/
theorem roeAvgMotoPressure_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgMotoPressure cfg Ul Ur =
      psiMoto cfg ^ cfg.gammaMoto * roeParamAvg Ul Ur 0 ^ (2 * cfg.gammaMoto) := rfl

/-- Defining formula for `roeAvgCarPressure`. -/
theorem roeAvgCarPressure_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgCarPressure cfg Ul Ur =
      psiCar cfg ^ cfg.gammaCar * roeParamAvg Ul Ur 2 ^ (2 * cfg.gammaCar) := rfl

/-- Defining formula for `roeAvgMotoSpeed`. -/
theorem roeAvgMotoSpeed_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgMotoSpeed cfg Ul Ur =
      roeParamAvg Ul Ur 1 / roeParamAvg Ul Ur 0 - roeAvgMotoPressure cfg Ul Ur := rfl

/-- Defining formula for `roeAvgCarSpeed`. -/
theorem roeAvgCarSpeed_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgCarSpeed cfg Ul Ur =
      roeParamAvg Ul Ur 3 / roeParamAvg Ul Ur 2 - roeAvgCarPressure cfg Ul Ur := rfl

/-- Strict positivity of `roeAvgMotoPressure` for physically admissible parameters on
`arPosCone`. -/
theorem roeAvgMotoPressure_pos {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    0 < roeAvgMotoPressure cfg Ul Ur :=
  mul_pos (Real.rpow_pos_of_pos (psiMoto_pos hcfg) _)
    (Real.rpow_pos_of_pos (roeParamAvg_zero_pos hl hr) _)

/-- Strict positivity of `roeAvgCarPressure` for physically admissible parameters on
`arPosCone`. -/
theorem roeAvgCarPressure_pos {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    0 < roeAvgCarPressure cfg Ul Ur :=
  mul_pos (Real.rpow_pos_of_pos (psiCar_pos hcfg) _)
    (Real.rpow_pos_of_pos (roeParamAvg_two_pos hl hr) _)

/-- Diagonal consistency $\overline{p}_m(U, U) = p_m(U_0)$ on `arPosCone`. -/
theorem roeAvgMotoPressure_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    roeAvgMotoPressure cfg U U = motoPressure cfg (U 0) := by
  rw [roeAvgMotoPressure_def, roeParamAvg_self, roeParamVec_zero, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hU.1.le, show (1 / 2 : ℝ) * (2 * cfg.gammaMoto) = cfg.gammaMoto by ring,
    motoPressure_eq_mul_rpow hcfg hU.1.le]

/-- Diagonal consistency $\overline{p}_c(U, U) = p_c(U_2)$ on `arPosCone`. -/
theorem roeAvgCarPressure_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    roeAvgCarPressure cfg U U = carPressure cfg (U 2) := by
  rw [roeAvgCarPressure_def, roeParamAvg_self, roeParamVec_two, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hU.2.le, show (1 / 2 : ℝ) * (2 * cfg.gammaCar) = cfg.gammaCar by ring,
    carPressure_eq_mul_rpow hcfg hU.2.le]

/-- Diagonal consistency $\overline{v}_m(U, U) = X_m / \rho_m - p_m(\rho_m)$ on `arPosCone`. -/
theorem roeAvgMotoSpeed_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    roeAvgMotoSpeed cfg U U = U 1 / U 0 - motoPressure cfg (U 0) := by
  rw [roeAvgMotoSpeed_def, roeParamAvg_self, roeParamVec_one, roeParamVec_zero,
    roeAvgMotoPressure_self hcfg hU, div_div, Real.mul_self_sqrt hU.1.le]

/-- Diagonal consistency $\overline{v}_c(U, U) = X_c / \rho_c - p_c(\rho_c)$ on `arPosCone`. -/
theorem roeAvgCarSpeed_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    roeAvgCarSpeed cfg U U = U 3 / U 2 - carPressure cfg (U 2) := by
  rw [roeAvgCarSpeed_def, roeParamAvg_self, roeParamVec_three, roeParamVec_two,
    roeAvgCarPressure_self hcfg hU, div_div, Real.mul_self_sqrt hU.2.le]

/-- Ratio identity $\overline{\beta}_1 / \overline{\alpha}_1 = \overline{v}_m + \overline{p}_m$
for motorcycles. -/
theorem roeParamAvg_one_div_zero_eq_add (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 1 / roeParamAvg Ul Ur 0 =
      roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur := by
  rw [roeAvgMotoSpeed_def]
  ring

/-- Explicit Roe ratio formula for motorcycles expressing
$\overline{v}_m + \overline{p}_m$ in terms of square-root density weights. -/
theorem roeAvgMotoSpeed_add_pressure_eq (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur =
      (Ur 1 / Real.sqrt (Ur 0) + Ul 1 / Real.sqrt (Ul 0)) /
        (Real.sqrt (Ur 0) + Real.sqrt (Ul 0)) := by
  rw [← roeParamAvg_one_div_zero_eq_add, roeParamAvg_one, roeParamAvg_zero,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  ring

/-- Ratio identity $\overline{\beta}_2 / \overline{\alpha}_2 = \overline{v}_c + \overline{p}_c$
for cars. -/
theorem roeParamAvg_three_div_two_eq_add (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeParamAvg Ul Ur 3 / roeParamAvg Ul Ur 2 =
      roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur := by
  rw [roeAvgCarSpeed_def]
  ring

/-- Explicit Roe ratio formula for cars expressing
$\overline{v}_c + \overline{p}_c$ in terms of square-root density weights. -/
theorem roeAvgCarSpeed_add_pressure_eq (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur =
      (Ur 3 / Real.sqrt (Ur 2) + Ul 3 / Real.sqrt (Ul 2)) /
        (Real.sqrt (Ur 2) + Real.sqrt (Ul 2)) := by
  rw [← roeParamAvg_three_div_two_eq_add, roeParamAvg_three, roeParamAvg_two,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  ring

/-! ### 2. Roe-Averaged Jacobian Matrix and Factorization -/

/-- Roe-averaged $4 \times 4$ Jacobian matrix $\overline{A}(U_l, U_r)$ built from
`roeAvgMotoPressure`, `roeAvgCarPressure`, `roeAvgMotoSpeed`, and `roeAvgCarSpeed`. -/
noncomputable def paperRoeMatrix (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let pm := roeAvgMotoPressure cfg Ul Ur
  let pc := roeAvgCarPressure cfg Ul Ur
  let wm := roeAvgMotoSpeed cfg Ul Ur + pm
  let wc := roeAvgCarSpeed cfg Ul Ur + pc
  Matrix.of
    ![![-(1 + cfg.gammaMoto) * pm, 1, 0, 0],
      ![-(cfg.gammaMoto * pm * wm + wm ^ 2), 2 * wm - pm, 0, 0],
      ![0, 0, -(1 + cfg.gammaCar) * pc, 1],
      ![0, 0, -(cfg.gammaCar * pc * wc + wc ^ 2), 2 * wc - pc]]

/-- Defining formula for `paperRoeMatrix`. -/
theorem paperRoeMatrix_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeMatrix cfg Ul Ur =
      (let pm := roeAvgMotoPressure cfg Ul Ur
       let pc := roeAvgCarPressure cfg Ul Ur
       let wm := roeAvgMotoSpeed cfg Ul Ur + pm
       let wc := roeAvgCarSpeed cfg Ul Ur + pc
       Matrix.of
         ![![-(1 + cfg.gammaMoto) * pm, 1, 0, 0],
           ![-(cfg.gammaMoto * pm * wm + wm ^ 2), 2 * wm - pm, 0, 0],
           ![0, 0, -(1 + cfg.gammaCar) * pc, 1],
           ![0, 0, -(cfg.gammaCar * pc * wc + wc ^ 2), 2 * wc - pc]]) := rfl

/-- Entrywise evaluation of `paperRoeMatrix`. -/
@[simp, grind =]
theorem paperRoeMatrix_apply (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) (i j : Fin 4) :
    paperRoeMatrix cfg Ul Ur i j =
      (let pm := roeAvgMotoPressure cfg Ul Ur
       let pc := roeAvgCarPressure cfg Ul Ur
       let wm := roeAvgMotoSpeed cfg Ul Ur + pm
       let wc := roeAvgCarSpeed cfg Ul Ur + pc
       ![![-(1 + cfg.gammaMoto) * pm, 1, 0, 0],
         ![-(cfg.gammaMoto * pm * wm + wm ^ 2), 2 * wm - pm, 0, 0],
         ![0, 0, -(1 + cfg.gammaCar) * pc, 1],
         ![0, 0, -(cfg.gammaCar * pc * wc + wc ^ 2), 2 * wc - pc]]) i j := rfl

private lemma blockC_mul_blockBInv_00 (a b pmf γ : ℝ) (ha : 0 < a) :
    (b - 2 * (γ + 1) * pmf * a ^ (1 + 2 * γ)) * (1 / (2 * a)) +
      a * (-b / (2 * a ^ 2)) = -(1 + γ) * (pmf * a ^ (2 * γ)) := by
  have h1 : a ^ (1 + 2 * γ) = a * a ^ (2 * γ) := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [h1]
  field_simp [ha.ne']
  ring

private lemma blockC_mul_blockBInv_10 (a b pmf γ : ℝ) (ha : 0 < a) :
    -(1 + 2 * γ) * pmf * b * a ^ (2 * γ) * (1 / (2 * a)) +
      (2 * b - pmf * a ^ (1 + 2 * γ)) * (-b / (2 * a ^ 2)) =
      -(γ * (pmf * a ^ (2 * γ)) * (b / a) + (b / a) ^ 2) := by
  have h1 : a ^ (1 + 2 * γ) = a * a ^ (2 * γ) := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [h1]
  field_simp [ha.ne']
  ring

private lemma blockC_mul_blockBInv_11 (a b pmf γ : ℝ) (ha : 0 < a) :
    (2 * b - pmf * a ^ (1 + 2 * γ)) * (1 / a) = 2 * (b / a) - pmf * a ^ (2 * γ) := by
  have h1 : a ^ (1 + 2 * γ) = a * a ^ (2 * γ) := by rw [Real.rpow_add ha, Real.rpow_one]
  rw [h1]
  field_simp [ha.ne']

private lemma roeCMatrix_mul_roeBInvMatrix_of_pos (cfg : TrafficGeometry) (Zbar : Fin 4 → ℝ)
    (hm0 : 0 < Zbar 0) (hc0 : 0 < Zbar 2) :
    roeCMatrix cfg Zbar * roeBInvMatrix Zbar =
      let pm := psiMoto cfg ^ cfg.gammaMoto * Zbar 0 ^ (2 * cfg.gammaMoto)
      let pc := psiCar cfg ^ cfg.gammaCar * Zbar 2 ^ (2 * cfg.gammaCar)
      let wm := Zbar 1 / Zbar 0
      let wc := Zbar 3 / Zbar 2
      Matrix.of
        ![![-(1 + cfg.gammaMoto) * pm, 1, 0, 0],
          ![-(cfg.gammaMoto * pm * wm + wm ^ 2), 2 * wm - pm, 0, 0],
          ![0, 0, -(1 + cfg.gammaCar) * pc, 1],
          ![0, 0, -(cfg.gammaCar * pc * wc + wc ^ 2), 2 * wc - pc]] := by
  ext i j
  match i, j with
  | 0, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_00 _ _ _ _ hm0
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hm0.ne']
  | 1, 0 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_10 _ _ _ _ hm0
  | 1, 1 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_11 _ _ _ _ hm0
  | 2, 2 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_00 _ _ _ _ hc0
  | 2, 3 => simp [Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hc0.ne']
  | 3, 2 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_10 _ _ _ _ hc0
  | 3, 3 => simpa [Matrix.mul_apply, Fin.sum_univ_four] using blockC_mul_blockBInv_11 _ _ _ _ hc0
  | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 3, 0 | 3, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact matrix factorization $\overline{C}(\overline{Z}) \overline{B}(\overline{Z})^{-1} =
\overline{A}(U_l, U_r)$ for states in `arPosCone`. -/
theorem roeCMatrix_mul_roeBInvMatrix_eq_paperRoeMatrix (cfg : TrafficGeometry)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    roeCMatrix cfg (roeParamAvg Ul Ur) * roeBInvMatrix (roeParamAvg Ul Ur) =
      paperRoeMatrix cfg Ul Ur := by
  rw [roeCMatrix_mul_roeBInvMatrix_of_pos cfg (roeParamAvg Ul Ur)
    (roeParamAvg_zero_pos hl hr) (roeParamAvg_two_pos hl hr)]
  ext i j
  simp only [Matrix.of_apply, paperRoeMatrix_apply, roeAvgMotoSpeed_def, roeAvgCarSpeed_def,
    roeAvgMotoPressure_def, roeAvgCarPressure_def, sub_add_cancel]

/-! ### 3. Averaged Eigenvalues, Eigenvectors, and Toro Properties (A) & (B) -/

/-- Averaged eigenvalues $(\overline{\lambda}_0, \overline{\lambda}_1, \overline{\lambda}_2,
\overline{\lambda}_3) = (\overline{v}_m - \gamma_m \overline{p}_m,\, \overline{v}_m,\,
\overline{v}_c - \gamma_c \overline{p}_c,\, \overline{v}_c)$ of `paperRoeMatrix`. -/
noncomputable def paperRoeEigenvalue (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let pm := roeAvgMotoPressure cfg Ul Ur
  let pc := roeAvgCarPressure cfg Ul Ur
  let vm := roeAvgMotoSpeed cfg Ul Ur
  let vc := roeAvgCarSpeed cfg Ul Ur
  ![vm - cfg.gammaMoto * pm, vm, vc - cfg.gammaCar * pc, vc]

/-- Defining formula for `paperRoeEigenvalue`. -/
theorem paperRoeEigenvalue_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeEigenvalue cfg Ul Ur =
      ![roeAvgMotoSpeed cfg Ul Ur - cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur,
        roeAvgMotoSpeed cfg Ul Ur,
        roeAvgCarSpeed cfg Ul Ur - cfg.gammaCar * roeAvgCarPressure cfg Ul Ur,
        roeAvgCarSpeed cfg Ul Ur] := rfl

/-- Acoustic motorcycle Roe eigenvalue $\overline{v}_m - \gamma_m \overline{p}_m$. -/
@[simp, grind =]
theorem paperRoeEigenvalue_zero (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeEigenvalue cfg Ul Ur 0 =
      roeAvgMotoSpeed cfg Ul Ur - cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur := rfl

/-- Contact motorcycle Roe eigenvalue $\overline{v}_m$. -/
@[simp, grind =]
theorem paperRoeEigenvalue_one (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeEigenvalue cfg Ul Ur 1 = roeAvgMotoSpeed cfg Ul Ur := rfl

/-- Acoustic car Roe eigenvalue $\overline{v}_c - \gamma_c \overline{p}_c$. -/
@[simp, grind =]
theorem paperRoeEigenvalue_two (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeEigenvalue cfg Ul Ur 2 =
      roeAvgCarSpeed cfg Ul Ur - cfg.gammaCar * roeAvgCarPressure cfg Ul Ur := rfl

/-- Contact car Roe eigenvalue $\overline{v}_c$. -/
@[simp, grind =]
theorem paperRoeEigenvalue_three (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeEigenvalue cfg Ul Ur 3 = roeAvgCarSpeed cfg Ul Ur := rfl

/-- Averaged right eigenvectors $(\overline{r}_0, \overline{r}_1, \overline{r}_2, \overline{r}_3)$
corresponding to `paperRoeEigenvalue`. -/
noncomputable def paperRoeRightEigenvector (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let pm := roeAvgMotoPressure cfg Ul Ur
  let pc := roeAvgCarPressure cfg Ul Ur
  let vm := roeAvgMotoSpeed cfg Ul Ur
  let vc := roeAvgCarSpeed cfg Ul Ur
  ![![1, vm + pm, 0, 0],
    ![1, vm + (1 + cfg.gammaMoto) * pm, 0, 0],
    ![0, 0, 1, vc + pc],
    ![0, 0, 1, vc + (1 + cfg.gammaCar) * pc]]

/-- Defining formula for `paperRoeRightEigenvector`. -/
theorem paperRoeRightEigenvector_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeRightEigenvector cfg Ul Ur =
      ![![1, roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur, 0, 0],
        ![1, roeAvgMotoSpeed cfg Ul Ur + (1 + cfg.gammaMoto) * roeAvgMotoPressure cfg Ul Ur, 0, 0],
        ![0, 0, 1, roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur],
        ![0, 0, 1,
          roeAvgCarSpeed cfg Ul Ur + (1 + cfg.gammaCar) * roeAvgCarPressure cfg Ul Ur]] := rfl

/-- Averaged right eigenvector $\overline{r}_0$ for the acoustic motorcycle mode. -/
@[simp, grind =]
theorem paperRoeRightEigenvector_zero (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeRightEigenvector cfg Ul Ur 0 =
      ![1, roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur, 0, 0] := rfl

/-- Averaged right eigenvector $\overline{r}_1$ for the contact motorcycle mode. -/
@[simp, grind =]
theorem paperRoeRightEigenvector_one (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeRightEigenvector cfg Ul Ur 1 =
      ![1, roeAvgMotoSpeed cfg Ul Ur + (1 + cfg.gammaMoto) * roeAvgMotoPressure cfg Ul Ur,
        0, 0] := rfl

/-- Averaged right eigenvector $\overline{r}_2$ for the acoustic car mode. -/
@[simp, grind =]
theorem paperRoeRightEigenvector_two (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeRightEigenvector cfg Ul Ur 2 =
      ![0, 0, 1, roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur] := rfl

/-- Averaged right eigenvector $\overline{r}_3$ for the contact car mode. -/
@[simp, grind =]
theorem paperRoeRightEigenvector_three (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeRightEigenvector cfg Ul Ur 3 =
      ![0, 0, 1,
        roeAvgCarSpeed cfg Ul Ur + (1 + cfg.gammaCar) * roeAvgCarPressure cfg Ul Ur] := rfl

/-- Biorthogonal left eigenvectors $(l_0, l_1, l_2, l_3)$ dual to
`paperRoeRightEigenvector`. -/
noncomputable def paperRoeLeftEigenvector (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let pm := roeAvgMotoPressure cfg Ul Ur
  let pc := roeAvgCarPressure cfg Ul Ur
  let vm := roeAvgMotoSpeed cfg Ul Ur
  let vc := roeAvgCarSpeed cfg Ul Ur
  ![![(cfg.gammaMoto * pm + vm + pm) / (cfg.gammaMoto * pm), -(1 / (cfg.gammaMoto * pm)), 0, 0],
    ![-(vm + pm) / (cfg.gammaMoto * pm), 1 / (cfg.gammaMoto * pm), 0, 0],
    ![0, 0, (cfg.gammaCar * pc + vc + pc) / (cfg.gammaCar * pc), -(1 / (cfg.gammaCar * pc))],
    ![0, 0, -(vc + pc) / (cfg.gammaCar * pc), 1 / (cfg.gammaCar * pc)]]

/-- Defining formula for `paperRoeLeftEigenvector`. -/
theorem paperRoeLeftEigenvector_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeLeftEigenvector cfg Ul Ur =
      (let pm := roeAvgMotoPressure cfg Ul Ur
       let pc := roeAvgCarPressure cfg Ul Ur
       let vm := roeAvgMotoSpeed cfg Ul Ur
       let vc := roeAvgCarSpeed cfg Ul Ur
       ![![(cfg.gammaMoto * pm + vm + pm) / (cfg.gammaMoto * pm),
           -(1 / (cfg.gammaMoto * pm)), 0, 0],
         ![-(vm + pm) / (cfg.gammaMoto * pm), 1 / (cfg.gammaMoto * pm), 0, 0],
         ![0, 0, (cfg.gammaCar * pc + vc + pc) / (cfg.gammaCar * pc),
           -(1 / (cfg.gammaCar * pc))],
         ![0, 0, -(vc + pc) / (cfg.gammaCar * pc), 1 / (cfg.gammaCar * pc)]]) := rfl

/-- Dual left eigenvector $l_0$ biorthogonal to `paperRoeRightEigenvector cfg Ul Ur 0`. -/
@[simp, grind =]
theorem paperRoeLeftEigenvector_zero (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeLeftEigenvector cfg Ul Ur 0 =
      ![(cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur + roeAvgMotoSpeed cfg Ul Ur +
          roeAvgMotoPressure cfg Ul Ur) / (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur),
        -(1 / (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur)), 0, 0] := rfl

/-- Dual left eigenvector $l_1$ biorthogonal to `paperRoeRightEigenvector cfg Ul Ur 1`. -/
@[simp, grind =]
theorem paperRoeLeftEigenvector_one (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeLeftEigenvector cfg Ul Ur 1 =
      ![-(roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur) /
          (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur),
        1 / (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur), 0, 0] := rfl

/-- Dual left eigenvector $l_2$ biorthogonal to `paperRoeRightEigenvector cfg Ul Ur 2`. -/
@[simp, grind =]
theorem paperRoeLeftEigenvector_two (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeLeftEigenvector cfg Ul Ur 2 = ![0, 0,
      (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur + roeAvgCarSpeed cfg Ul Ur +
        roeAvgCarPressure cfg Ul Ur) / (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur),
      -(1 / (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur))] := rfl

/-- Dual left eigenvector $l_3$ biorthogonal to `paperRoeRightEigenvector cfg Ul Ur 3`. -/
@[simp, grind =]
theorem paperRoeLeftEigenvector_three (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeLeftEigenvector cfg Ul Ur 3 = ![0, 0,
      -(roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur) /
        (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur),
      1 / (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur)] := rfl

/-- Right eigenpair verification $\overline{A}(U_l, U_r) \overline{r}_i =
\overline{\lambda}_i \overline{r}_i$ for each mode `i : Fin 4`. -/
theorem isRightEigenpair_paperRoeMatrix (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) (i : Fin 4) :
    IsRightEigenpair (paperRoeMatrix cfg Ul Ur) (paperRoeEigenvalue cfg Ul Ur i)
      (paperRoeRightEigenvector cfg Ul Ur i) := by
  rw [isRightEigenpair_iff]
  refine ⟨?_, ?_⟩
  · fin_cases i
    · exact fun h ↦ by simpa using congrFun h 0
    · exact fun h ↦ by simpa using congrFun h 0
    · exact fun h ↦ by simpa using congrFun h 2
    · exact fun h ↦ by simpa using congrFun h 2
  · ext k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Exact biorthogonality $l_i \cdot \overline{r}_j = \delta_{ij}$ for `paperRoeLeftEigenvector` and
`paperRoeRightEigenvector` on `arPosCone`. -/
theorem paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone)
    (i j : Fin 4) : paperRoeLeftEigenvector cfg Ul Ur i ⬝ᵥ paperRoeRightEigenvector cfg Ul Ur j =
      if i = j then 1 else 0 := by
  have hgm := hcfg.gammaMoto_pos.ne'
  have hgc := hcfg.gammaCar_pos.ne'
  have hpm := (roeAvgMotoPressure_pos hcfg hl hr).ne'
  have hpc := (roeAvgCarPressure_pos hcfg hl hr).ne'
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_four] <;>
    field_simp [hgm, hpm, hgc, hpc] <;> ring

/-- Linear independence of the four averaged right eigenvectors `paperRoeRightEigenvector` on
`arPosCone`. -/
theorem linearIndependent_paperRoeRightEigenvector {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    LinearIndependent ℝ (paperRoeRightEigenvector cfg Ul Ur) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hdot : paperRoeLeftEigenvector cfg Ul Ur i ⬝ᵥ
      (∑ j : Fin 4, c j • paperRoeRightEigenvector cfg Ul Ur j) = 0 := by
    rw [hsum, dotProduct_zero]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul,
    paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr] at hdot
  simpa using hdot

/-- Spectral reconstruction $\overline{A}(U_l, U_r) = R\,\mathrm{diag}(\overline{\lambda})\,L$
via `roeSpectralMatrix`. -/
theorem paperRoeMatrix_eq_roeSpectralMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    paperRoeMatrix cfg Ul Ur =
      roeSpectralMatrix (paperRoeRightEigenvector cfg Ul Ur) (paperRoeLeftEigenvector cfg Ul Ur)
        (paperRoeEigenvalue cfg Ul Ur) :=
  eq_roeSpectralMatrix_of_rightEigenpair
    (roeLeftMatrix_mul_roeEigenMatrix_eq_one
      (paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr))
    (isRightEigenpair_paperRoeMatrix cfg Ul Ur)

/-- Toro Property (A) (`IsHyperbolicRoeMatrix`): `paperRoeMatrix cfg` is real-diagonalizable at
every pair of states in `arPosCone`. -/
theorem isHyperbolicRoeMatrix_paperRoeMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsHyperbolicRoeMatrix (paperRoeMatrix cfg) arPosCone := fun _ hl _ hr ↦
  isHyperbolicMatrixAt_of_biorthogonal
    (paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr)
    (isRightEigenpair_paperRoeMatrix cfg _ _)

/-- Monotone-sorted eigenvalue and linearly-independent eigenvector ordering for `paperRoeMatrix`:
for every physical configuration and pair `Ul, Ur ∈ arPosCone`, there exists a permutation
$\sigma \in S_4$ sorting `paperRoeEigenvalue cfg Ul Ur ∘ σ` in nondecreasing order while preserving
linear independence of the reordered right eigenvectors and the right-eigenpair relation. -/
theorem exists_perm_monotone_paperRoeEigenvalue {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    ∃ σ : Equiv.Perm (Fin 4),
      Monotone (paperRoeEigenvalue cfg Ul Ur ∘ σ) ∧
      LinearIndependent ℝ (paperRoeRightEigenvector cfg Ul Ur ∘ σ) ∧
      ∀ i : Fin 4, IsRightEigenpair (paperRoeMatrix cfg Ul Ur)
        ((paperRoeEigenvalue cfg Ul Ur ∘ σ) i) ((paperRoeRightEigenvector cfg Ul Ur ∘ σ) i) :=
  ⟨Tuple.sort (paperRoeEigenvalue cfg Ul Ur),
    Tuple.monotone_sort _,
    (linearIndependent_equiv _).mpr (linearIndependent_paperRoeRightEigenvector hcfg hl hr),
    fun i ↦ isRightEigenpair_paperRoeMatrix cfg Ul Ur (Tuple.sort (paperRoeEigenvalue cfg Ul Ur) i)⟩

/-- Diagonal agreement `paperRoeMatrix cfg U U = arExactJacobian cfg U` on `arPosCone`. -/
theorem paperRoeMatrix_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) : paperRoeMatrix cfg U U = arExactJacobian cfg U := by
  have hpm := roeAvgMotoPressure_self hcfg hU
  have hpc := roeAvgCarPressure_self hcfg hU
  have hvm := roeAvgMotoSpeed_self hcfg hU
  have hvc := roeAvgCarSpeed_self hcfg hU
  ext i j
  match i, j with
  | 0, 0 =>
    change -(1 + cfg.gammaMoto) * roeAvgMotoPressure cfg U U =
      -(cfg.gammaMoto + 1) * motoPressure cfg (U 0)
    rw [hpm]
    ring
  | 0, 1 | 2, 3 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 3, 0 | 3, 1 => simp
  | 1, 0 =>
    change -(cfg.gammaMoto * roeAvgMotoPressure cfg U U *
        (roeAvgMotoSpeed cfg U U + roeAvgMotoPressure cfg U U) +
        (roeAvgMotoSpeed cfg U U + roeAvgMotoPressure cfg U U) ^ 2) =
      -(U 1 ^ 2 / U 0 ^ 2 + cfg.gammaMoto * motoPressure cfg (U 0) * U 1 / U 0)
    rw [hpm, hvm, sub_add_cancel, div_pow]
    ring
  | 1, 1 =>
    change 2 * (roeAvgMotoSpeed cfg U U + roeAvgMotoPressure cfg U U) -
        roeAvgMotoPressure cfg U U = 2 * U 1 / U 0 - motoPressure cfg (U 0)
    rw [hpm, hvm, sub_add_cancel]
    ring
  | 2, 2 =>
    change -(1 + cfg.gammaCar) * roeAvgCarPressure cfg U U =
      -(cfg.gammaCar + 1) * carPressure cfg (U 2)
    rw [hpc]
    ring
  | 3, 2 =>
    change -(cfg.gammaCar * roeAvgCarPressure cfg U U *
        (roeAvgCarSpeed cfg U U + roeAvgCarPressure cfg U U) +
        (roeAvgCarSpeed cfg U U + roeAvgCarPressure cfg U U) ^ 2) =
      -(U 3 ^ 2 / U 2 ^ 2 + cfg.gammaCar * carPressure cfg (U 2) * U 3 / U 2)
    rw [hpc, hvc, sub_add_cancel, div_pow]
    ring
  | 3, 3 =>
    change 2 * (roeAvgCarSpeed cfg U U + roeAvgCarPressure cfg U U) - roeAvgCarPressure cfg U U =
      2 * U 3 / U 2 - carPressure cfg (U 2)
    rw [hpc, hvc, sub_add_cancel]
    ring

/-- Toro Property (B) (`IsConsistentRoeMatrix`): `paperRoeMatrix cfg` agrees with the exact
flux Jacobian `jacobianMatrix (arFlux cfg)` along the diagonal of `arPosCone`. -/
theorem isConsistentRoeMatrix_paperRoeMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsConsistentRoeMatrix (arFlux cfg) (paperRoeMatrix cfg) arPosCone := fun U hU ↦ by
  rw [paperRoeMatrix_self hcfg hU, jacobianMatrix_arFlux_eq_arExactJacobian hcfg hU.1 hU.2]

end Papers.arxiv_2306_00692
