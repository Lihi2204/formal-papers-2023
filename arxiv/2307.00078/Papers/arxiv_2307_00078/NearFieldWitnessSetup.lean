module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_00078.EffectiveFIM
public import Papers.arxiv_2307_00078.NearFieldDerivatives

/-!
# Near-Field Separated-Centroid Witness Geometry and Dual-Role Reciprocity

Formalizes the shared separated-centroid, non-coplanar 3D near-field array witness geometry
(`nfWitnessPB`, `nfWitnessPU`, `nfWitnessSB`, `nfWitnessSU`, $0 < d_{BU} < d_{\mathrm{f}}$),
identity/time-division signaling (`nfWitnessF`, `nfWitnessX`, `nfDualF`, `nfDualX`), exact
distances, orientation Jacobian columns, rational phase factors, and the dual-role reciprocity
positive-definiteness reduction (`arXiv:2307.00078v1`, Section II-A/II-B and Section IV Table 1).

## Main declarations

- `Papers.arxiv_2307_00078.nfWitnessPB`, `Papers.arxiv_2307_00078.nfWitnessPU`,
  `Papers.arxiv_2307_00078.nfWitnessSB`, `Papers.arxiv_2307_00078.nfWitnessSU`,
  `Papers.arxiv_2307_00078.nfWitnessF`, `Papers.arxiv_2307_00078.nfWitnessX`,
  `Papers.arxiv_2307_00078.nfDualF`, `Papers.arxiv_2307_00078.nfDualX`,
  `Papers.arxiv_2307_00078.nfWitnessBeta`, `Papers.arxiv_2307_00078.nfDualBeta`:
  separated-centroid 3D array witness geometries, signaling schedules, and gain nuisance blocks.
- `Papers.arxiv_2307_00078.nfWitness_separated_centroids_nearField`,
  `Papers.arxiv_2307_00078.nfWitness_separated_centroids_nearField_of_diam_ge`: verifies
  $\mathbf{p}_U \neq \mathbf{p}_B$ and $0 < d_{BU} < d_{\mathrm{f}}$ for all apertures
  $D \ge 5$ (including the true max array diameter $D_{\max} = \sqrt{73}$).
- `Papers.arxiv_2307_00078.nfWitness_global_coords`,
  `Papers.arxiv_2307_00078.nfWitness_dists`,
  `Papers.arxiv_2307_00078.nfWitness_orient_cols`,
  `Papers.arxiv_2307_00078.nfWitness_dest_orient_cols`,
  `Papers.arxiv_2307_00078.nfWitness_exp_helpers`: exact witness coordinates, distances,
  Jacobian columns, and phase values.
- `Papers.arxiv_2307_00078.nfDual_gaussianFIM_posDef_of_primal_sum`,
  `Papers.arxiv_2307_00078.nfDual_beta_sum_eq`,
  `Papers.arxiv_2307_00078.nearField_gaussianFIM_posDef_neg_left`: Cauchy–Schwarz reciprocity
  and sign-flip positive-definiteness transfer lemmas.

## Source correspondence

- `main.tex` Section II-A (`fraunhoferDist`, line 510),
  Section II-B (`lines 519–524`), and Section IV (`Table 1`, `lines 675–698`, and `line 699`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

/-! ### 1. Separated-Centroid Near-Field Array Witness Geometries -/

/-- Separated source centroid $\mathbf{p}_B = [0, 0, 0]^T$ for the near-field witness. -/
def nfWitnessPB : Fin 3 → ℝ := 0

/-- Separated destination centroid $\mathbf{p}_U = [0, 0, 4]^T \neq \mathbf{p}_B$ strictly
inside the near-field Fraunhofer distance $d_{\mathrm{f}} = 2 D^2 / \lambda \ge 12.5 > 4$. -/
def nfWitnessPU : Fin 3 → ℝ := ![0, 0, 4]

/-- Verification that the witness centroids $\mathbf{p}_B, \mathbf{p}_U$ are distinct and lie
strictly inside the near-field regime $0 < d_{BU} < d_{\mathrm{f}}$ at source array diameter
$D = 5$ and wavelength $\lambda = 4$ (and hence also at the true max array diameter
$D_{\max} = \sqrt{73} > 5$ of `nfWitnessSU`, where $d_{\mathrm{f}} = 36.5$). -/
theorem nfWitness_separated_centroids_nearField :
    nfWitnessPU ≠ nfWitnessPB ∧
      0 < centroidDist nfWitnessPB nfWitnessPU ∧
      centroidDist nfWitnessPB nfWitnessPU < fraunhoferDist 5 4 := by
  have hd : centroidDist nfWitnessPB nfWitnessPU = 4 := by
    simp only [nfWitnessPB, nfWitnessPU, centroidDist_def, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    rw [show (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + (4 - 0) * (4 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := congr_fun h 2
    simp [nfWitnessPB, nfWitnessPU] at h2
  · rw [hd]; norm_num
  · rw [hd, fraunhoferDist_def]; norm_num

/-- Monotonicity extension of `nfWitness_separated_centroids_nearField` to any aperture
diameter $D \ge 5$, including the true maximum array diameter $D_{\max} = \sqrt{73}$ across
`nfWitnessSB` and `nfWitnessSU` (where `fraunhoferDist (Real.sqrt 73) 4 = 36.5 > 4`). -/
theorem nfWitness_separated_centroids_nearField_of_diam_ge {D : ℝ} (hD : 5 ≤ D) :
    centroidDist nfWitnessPB nfWitnessPU < fraunhoferDist D 4 := by
  have h5 := nfWitness_separated_centroids_nearField.2.2
  have hle : fraunhoferDist 5 4 ≤ fraunhoferDist D 4 := by
    simp only [fraunhoferDist_def]
    nlinarith
  exact lt_of_lt_of_le h5 hle

/-- Reference source antenna coordinates ($N_B = 3$) for the near-field witness. -/
def nfWitnessSB : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![0, 3, 0]
  | 2 => ![0, 0, 4]

/-- Reference destination antenna coordinates ($N_U = 6$) relative to $\mathbf{p}_U =
[0, 0, 4]^T$ for the near-field 3D and joint 6D identifiability witness. -/
def nfWitnessSU : Fin 6 → Fin 3 → ℝ
  | 0 => ![0, 3, 0]
  | 1 => ![0, 0, -8]
  | 2 => ![4, 0, -4]
  | 3 => ![3, 0, -4]
  | 4 => ![0, -3, -4]
  | 5 => ![4, 3, -4]

/-- Constant all-ones pilot vector ($T = 1, N_D = 3$) for the near-field witness (the
unit-norm rescaling $3^{-1/2}\mathbf{x}$ scales the positive-definite FIM by $1/3$). -/
@[expose] def nfWitnessX : Fin 1 → Fin 3 → ℂ := fun _ _ ↦ 1

/-- Identity precoding matrix (no beamforming, $\mathbf{F} = \mathbf{I}_3$) for the near-field
witness. -/
@[expose] def nfWitnessF : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ := fun _ ↦ 1

/-- Entrywise expansion of `nfWitnessF`. -/
@[simp]
theorem nfWitnessF_apply (t : Fin 1) : nfWitnessF t = 1 := rfl

/-- Entrywise expansion of `nfWitnessX`. -/
@[simp]
theorem nfWitnessX_apply (t : Fin 1) (d : Fin 3) : nfWitnessX t d = 1 := rfl

/-- Single-antenna time-division precoding ($T = 6, N_B' = 6, N_D' = 1$) for dual-role
near-field witnesses. -/
@[expose] def nfDualF : Fin 6 → Matrix (Fin 6) (Fin 1) ℂ := fun t ↦
  Matrix.of fun u _ ↦ if u = t then 1 else 0

/-- Entrywise expansion of `nfDualF`. -/
@[simp]
theorem nfDualF_apply (t u : Fin 6) (d : Fin 1) :
    nfDualF t u d = if u = t then 1 else 0 := rfl

/-- Unit pilot symbol ($T = 6, N_D' = 1$) for dual-role near-field witnesses. -/
@[expose] def nfDualX : Fin 6 → Fin 1 → ℂ := fun _ _ ↦ 1

/-- Entrywise expansion of `nfDualX`. -/
@[simp]
theorem nfDualX_apply (t : Fin 6) (d : Fin 1) : nfDualX t d = 1 := rfl

/-- Canonical complex-gain nuisance derivatives $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]$ for
the primal near-field witness. -/
@[expose] def nfWitnessBeta : Fin 2 → Fin 1 → Fin 6 → ℂ := fun b ↦
  if b = 0 then
    nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfWitnessX
  else
    nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
      nfWitnessF nfWitnessX

/-- Entrywise expansion of `nfWitnessBeta`. -/
@[simp]
theorem nfWitnessBeta_apply (b : Fin 2) :
    nfWitnessBeta b =
      if b = 0 then
        nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
          nfWitnessF nfWitnessX
      else
        nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
          nfWitnessF nfWitnessX := rfl

/-- Canonical complex-gain nuisance derivatives $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]$ for
the dual-role near-field witness. -/
@[expose] def nfDualBeta : Fin 2 → Fin 6 → Fin 3 → ℂ := fun b ↦
  if b = 0 then
    nearFieldDerivBetaRe 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB nfDualF nfDualX
  else
    nearFieldDerivBetaIm 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB nfDualF nfDualX

/-- Entrywise expansion of `nfDualBeta`. -/
@[simp]
theorem nfDualBeta_apply (b : Fin 2) :
    nfDualBeta b =
      if b = 0 then
        nearFieldDerivBetaRe 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
          nfDualF nfDualX
      else
        nearFieldDerivBetaIm 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
          nfDualF nfDualX := rfl

/-! ### 2. Exact Coordinates, Distances, Orientation Columns, and Phases -/

/-- Exact global coordinates for the near-field witness source and destination arrays. -/
theorem nfWitness_global_coords :
    (globalCoord nfWitnessPB 0 (nfWitnessSB 0) = ![0, 0, 0] ∧
     globalCoord nfWitnessPB 0 (nfWitnessSB 1) = ![0, 3, 0] ∧
     globalCoord nfWitnessPB 0 (nfWitnessSB 2) = ![0, 0, 4]) ∧
    (globalCoord nfWitnessPU 0 (nfWitnessSU 0) = ![0, 3, 4] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 1) = ![0, 0, -4] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 2) = ![4, 0, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 3) = ![3, 0, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 4) = ![0, -3, 0] ∧
     globalCoord nfWitnessPU 0 (nfWitnessSU 5) = ![4, 3, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [globalCoord_def, localCoord_def, orientationMatrix_zero, nfWitnessPB, nfWitnessPU,
        nfWitnessSB, nfWitnessSU, show (4 : ℝ) + -8 = -4 by norm_num]

/-- Exact antenna-pair Euclidean distances $d_{bu}$ for the $3 \times 6$ near-field witness. -/
theorem nfWitness_dists :
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 0) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 0) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 0) = 3) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 1) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 1) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 1) = 8) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 2) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 2) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 2) =
       4 * Real.sqrt 2) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 3) = 3 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 3) =
       3 * Real.sqrt 2 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 3) = 5) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 4) = 3 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 4) = 6 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 4) = 5) ∧
    (nearFieldDist nfWitnessPB 0 (nfWitnessSB 0) nfWitnessPU 0 (nfWitnessSU 5) = 5 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 1) nfWitnessPU 0 (nfWitnessSU 5) = 4 ∧
     nearFieldDist nfWitnessPB 0 (nfWitnessSB 2) nfWitnessPU 0 (nfWitnessSU 5) = Real.sqrt 41) := by
  have hc := nfWitness_global_coords
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [nearFieldDist_def, centroidDist_def, hc, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · rw [show (0 - 0) * (0 - 0) + (3 - 0) * (3 - 0) + (4 - 0) * (4 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (3 - 3) * (3 - 3) + (4 - 0) * (4 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (3 - 0) * (3 - 0) + (4 - 4) * (4 - 4) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + (-4 - 0) * (-4 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 3) * (0 - 3) + (-4 - 0) * (-4 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + (-4 - 4) * (-4 - 4) = (8 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 3) * (0 - 3) + (0 - 0) * (0 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (0 - 0) * (0 - 0) + (0 - 4) * (0 - 4) = (4 : ℝ) ^ 2 * 2 by
        norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [show (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (3 - 0) * (3 - 0) + (0 - 3) * (0 - 3) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 * 2 by
        norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [show (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) + (0 - 4) * (0 - 4) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 0) * (-3 - 0) + (0 - 0) * (0 - 0) = (3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 3) * (-3 - 3) + (0 - 0) * (0 - 0) = (6 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (0 - 0) * (0 - 0) + (-3 - 0) * (-3 - 0) + (0 - 4) * (0 - 4) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (3 - 0) * (3 - 0) + (0 - 0) * (0 - 0) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show (4 - 0) * (4 - 0) + (3 - 3) * (3 - 3) + (0 - 0) * (0 - 0) = (4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · norm_num

/-- Exact source orientation Jacobian columns
$\partial (\mathbf{Q}_B(\mathbf{0}) \widetilde{\mathbf{s}}_{B,b}) / \partial \Phi_{B,k}$
for the separated-centroid near-field witness. -/
theorem nfWitness_orient_cols :
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 1 = ![-3, 0, 0] ∧
     orientationMatrixDeriv 0 0 *ᵥ nfWitnessSB 2 = ![0, 0, 0]) ∧
    (orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 1 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSB 2 = ![4, 0, 0]) ∧
    (orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 1 = ![0, 0, 3] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSB 2 = ![0, -4, 0]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, nfWitnessSB,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact destination orientation Jacobian columns
$\partial (\mathbf{Q}_U(\mathbf{0}) \widetilde{\mathbf{s}}_{U,u}) / \partial \Phi_{U,k}$
for the separated-centroid near-field witness. -/
theorem nfWitness_dest_orient_cols :
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 0 = ![-3, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 0 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 0 = ![0, 0, 3]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 1 = ![0, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 1 = ![-8, 0, 0] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 1 = ![0, 8, 0]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 2 = ![0, 4, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 2 = ![-4, 0, -4] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 2 = ![0, 4, 0]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 3 = ![0, 3, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 3 = ![-4, 0, -3] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 3 = ![0, 4, 0]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 4 = ![3, 0, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 4 = ![-4, 0, 0] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 4 = ![0, 4, -3]) ∧
    (orientationMatrixDeriv 0 0 *ᵥ nfWitnessSU 5 = ![-3, 4, 0] ∧
     orientationMatrixDeriv 0 1 *ᵥ nfWitnessSU 5 = ![-4, 0, -4] ∧
     orientationMatrixDeriv 0 2 *ᵥ nfWitnessSU 5 = ![0, 4, 3]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    ext i
    fin_cases i <;>
      simp [orientationMatrixDeriv_def, TauCeti.crossProductMatrix_apply, nfWitnessSU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact complex phase factors at rational propagation distances for the near-field witness. -/
theorem nfWitness_exp_helpers :
    Complex.exp (-(Complex.I * (2 * Real.pi * (8 / 4)))) = 1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (6 / 4)))) = -1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (5 / 4)))) = -Complex.I ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (4 / 4)))) = 1 ∧
    Complex.exp (-(Complex.I * (2 * Real.pi * (3 / 4)))) = Complex.I ∧
    Complex.exp (-(Complex.I * (2 * Real.pi))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harg : -(Complex.I * (2 * Real.pi * (8 / 4))) =
        (-2 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-2)
  · have harg : -(Complex.I * (2 * Real.pi * (6 / 4))) =
        -(Real.pi * Complex.I) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi * (5 / 4))) =
        (-Real.pi / 2 : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi * (4 / 4))) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)
  · have harg : -(Complex.I * (2 * Real.pi * (3 / 4))) =
        (Real.pi / 2 : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
      Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  · have harg : -(Complex.I * (2 * Real.pi)) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)

/-! ### 3. Dual-Role Reciprocity and Positive-Definiteness Transfer -/

/-- Dual-role reduction: if a primal 1-slot $6$-antenna FIM `gaussianFIM 2 dμPrim` is positive
definite and `dμPrim idx 0 u = ∑ b : Fin 3, dμDual idx u b`, then the $6$-slot $3$-antenna
dual FIM `gaussianFIM 2 dμDual` is positive definite. -/
theorem nfDual_gaussianFIM_posDef_of_primal_sum {ι : Type*} [Finite ι]
    (dμPrim : ι → Fin 1 → Fin 6 → ℂ) (dμDual : ι → Fin 6 → Fin 3 → ℂ)
    (hprim : (gaussianFIM 2 dμPrim).PosDef)
    (hsum : ∀ idx (u : Fin 6), dμPrim idx 0 u = ∑ b : Fin 3, dμDual idx u b) :
    (gaussianFIM 2 dμDual).PosDef := by
  have := Fintype.ofFinite ι
  have hpsd : (gaussianFIM 2 dμDual).PosSemidef := gaussianFIM_posSemidef (by norm_num) dμDual
  refine ⟨hpsd.1, fun {z} hz ↦ ?_⟩
  have hprim_pos := hprim.2 hz
  rw [gaussianFIM_finsupp_quadForm_eq] at hprim_pos
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  simp only [Fin.sum_univ_one, Fin.isValue, h22, one_mul] at hprim_pos
  have hquad_dual :
      (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * (gaussianFIM 2 dμDual) i j * zj) =
      ∑ u : Fin 6, ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b) := by
    rw [gaussianFIM_finsupp_quadForm_eq, h22, one_mul]
  have hcs :
      (∑ u : Fin 6, Complex.normSq (∑ i, (z i : ℂ) * dμPrim i 0 u)) ≤
      3 * (∑ u : Fin 6, ∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b)) := by
    have hsq3 : ∀ g : Fin 3 → ℝ, (∑ b : Fin 3, g b) ^ 2 ≤ 3 * ∑ b : Fin 3, g b ^ 2 := fun g ↦ by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 1 - g 2), sq_nonneg (g 0 - g 2)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hsum_u :
        (∑ i, (z i : ℂ) * dμPrim i 0 u) =
        ∑ b : Fin 3, ∑ i, (z i : ℂ) * dμDual i u b := by
      simp_rw [hsum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_u, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    have hre := hsq3 (fun b ↦ (∑ i, (z i : ℂ) * dμDual i u b).re)
    have him := hsq3 (fun b ↦ (∑ i, (z i : ℂ) * dμDual i u b).im)
    simp only [sq] at hre him
    have hrhs :
        3 * (∑ b : Fin 3, Complex.normSq (∑ i, (z i : ℂ) * dμDual i u b)) =
        (3 * ∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).re *
          (∑ i, (z i : ℂ) * dμDual i u b).re) +
        (3 * ∑ b : Fin 3, (∑ i, (z i : ℂ) * dμDual i u b).im *
          (∑ i, (z i : ℂ) * dμDual i u b).im) := by
      simp only [Complex.normSq_apply, Finset.sum_add_distrib, mul_add]
    rw [hrhs]
    linarith
  rw [hquad_dual]
  linarith

/-- Reciprocity symmetry of Euclidean propagation distances between the primal and dual-role
near-field witness configurations. -/
theorem nfDual_dist_symm (b : Fin 3) (x : Fin 6) :
    nearFieldDist nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b) =
      nearFieldDist nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU x) := by
  simp only [nearFieldDist_def, centroidDist_def, dotProduct, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Identity-precoding transmit inner sum $\sum_d F_{0,b,d} x_{0,d} = 1$ for `nfWitnessF` and
`nfWitnessX`. -/
theorem nfWitness_fx_one (b : Fin 3) :
    (∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d) = 1 := by
  fin_cases b <;> simp [nfWitnessF_apply, nfWitnessX_apply, Matrix.one_apply]

/-- Time-division dual-role precoding selector
$\sum_d F^{\mathrm{dual}}_{x,x',d} x^{\mathrm{dual}}_{x,d} = \delta_{x',x}$. -/
theorem nfDual_fdx_eq (x x' : Fin 6) :
    (∑ d : Fin 1, nfDualF x x' d * nfDualX x d) = if x' = x then 1 else 0 := by
  simp [nfDualF_apply, nfDualX_apply]

/-- Reciprocity identity equating the primal complex-gain derivative `nfWitnessBeta c 0 u` to
the sum across dual destination antennas $\sum_b \mathrm{nfDualBeta}\; c\; u\; b$. -/
theorem nfDual_beta_sum_eq (c : Fin 2) (u : Fin 6) :
    nfWitnessBeta c 0 u = ∑ b : Fin 3, nfDualBeta c u b := by
  have hdelay_symm : ∀ (b : Fin 3) (x : Fin 6),
      nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b) =
        nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU x) :=
    fun b x ↦ by simp only [nearFieldDelay_def, nfDual_dist_symm b x]
  have hsumR_all :
      (∑ b : Fin 3, ∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d *
        Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u)))) =
      ∑ b : Fin 3, ∑ x : Fin 6, ∑ d : Fin 1, nfDualF u x d * nfDualX u d *
        Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b))) := by
    have hsumR : ∀ b : Fin 3,
        (∑ x : Fin 6, (∑ d : Fin 1, nfDualF u x d * nfDualX u d) *
          Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0 (nfWitnessSB b)))) =
        Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
          nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))) := by
      intro b
      simp_rw [nfDual_fdx_eq u, hdelay_symm b]
      simp
    calc
      (∑ b : Fin 3, ∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d *
          Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))))
          = ∑ b : Fin 3, (∑ d : Fin 3, nfWitnessF 0 b d * nfWitnessX 0 d) *
              Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
                nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0
                  (nfWitnessSU u))) := by
            refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
      _ = ∑ b : Fin 3, Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
            nearFieldDelay 4 nfWitnessPB 0 (nfWitnessSB b) nfWitnessPU 0 (nfWitnessSU u))) := by
            refine Finset.sum_congr rfl fun b _ ↦ by rw [nfWitness_fx_one b, one_mul]
      _ = ∑ b : Fin 3, ∑ x : Fin 6, (∑ d : Fin 1, nfDualF u x d * nfDualX u d) *
            Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
              nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0
                (nfWitnessSB b))) := by
            refine Finset.sum_congr rfl fun b _ ↦ (hsumR b).symm
      _ = ∑ b : Fin 3, ∑ x : Fin 6, ∑ d : Fin 1, nfDualF u x d * nfDualX u d *
            Complex.exp (-Complex.I * (2 * Real.pi * ((1 : ℝ) : ℂ) *
              nearFieldDelay 4 nfWitnessPU 0 (nfWitnessSU x) nfWitnessPB 0
                (nfWitnessSB b))) := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦
              Finset.sum_mul _ _ _
  fin_cases c
  · simp only [nfWitnessBeta_apply, nfDualBeta_apply, Fin.zero_eta, ↓reduceIte,
      nearFieldDerivBetaRe_apply]
    exact hsumR_all
  · simp only [nfWitnessBeta_apply, nfDualBeta_apply, Fin.mk_one, one_ne_zero,
      ↓reduceIte, nearFieldDerivBetaIm_apply, nearFieldDerivBetaRe_apply]
    rw [← Finset.mul_sum, hsumR_all]

/-- Negating the first derivative block preserves strict positive definiteness of the joint
`gaussianFIM`. -/
theorem nearField_gaussianFIM_posDef_neg_left {m₁ m₂ n : Type*} [Finite m₁] [Finite m₂]
    [Finite n] {T NU : ℕ} {σSq : ℝ}
    (dμ₁ dμ₁' : m₁ → Fin T → Fin NU → ℂ) (dμ₂ : m₂ → Fin T → Fin NU → ℂ)
    (dμBeta : n → Fin T → Fin NU → ℂ)
    (hneg : ∀ k t u, dμ₁' k t u = -dμ₁ k t u)
    (hpd : (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta)).PosDef) :
    (gaussianFIM σSq (Sum.elim (Sum.elim dμ₁' dμ₂) dμBeta)).PosDef := by
  classical
  have := Fintype.ofFinite m₁
  have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n
  refine ⟨gaussianFIM_isHermitian σSq _, fun {z} hz ↦ ?_⟩
  let f : (m₁ ⊕ m₂) ⊕ n → ℝ := fun
    | Sum.inl (Sum.inl i) => -z (Sum.inl (Sum.inl i))
    | Sum.inl (Sum.inr j) => z (Sum.inl (Sum.inr j))
    | Sum.inr b => z (Sum.inr b)
  let z' : (m₁ ⊕ m₂) ⊕ n →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hz' : z' ≠ 0 := by
    intro h0
    apply hz
    ext ((i | j) | b)
    · have hi := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inl i))
      simp only [z', f, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero,
        Pi.zero_apply, neg_eq_zero] at hi
      simpa using hi
    · have hj := congr_fun (congrArg DFunLike.coe h0) (Sum.inl (Sum.inr j))
      simpa [z', f] using hj
    · have hb := congr_fun (congrArg DFunLike.coe h0) (Sum.inr b)
      simpa [z', f] using hb
  have hpos := hpd.2 hz'
  rw [gaussianFIM_finsupp_quadForm_eq] at hpos ⊢
  have hsum : ∀ t u,
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁' dμ₂) dμBeta) x t u) =
      (∑ x : (m₁ ⊕ m₂) ⊕ n,
        ((z' x : ℝ) : ℂ) * (Sum.elim (Sum.elim dμ₁ dμ₂) dμBeta) x t u) := by
    intro t u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, z', f,
      Finsupp.equivFunOnFinite_symm_apply_apply, hneg, Complex.ofReal_neg, neg_mul, mul_neg]
  simp_rw [hsum]
  exact hpos

end Papers.arxiv_2307_00078
