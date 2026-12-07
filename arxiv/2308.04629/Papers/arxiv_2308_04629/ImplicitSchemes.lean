module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h,
"Instabilities of explicit finite difference schemes with ghost points on the diffusion equation",
arXiv:2308.04629 (v2), https://arxiv.org/abs/2308.04629v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

/-!
# Implicit Time-Integration Schemes: Crank–Nicolson and TR-BDF2

Linear stability, stiff-mode asymptotics, discrete positivity, spatial monotonicity preservation,
and composite Runge–Kutta structure for the Crank–Nicolson and TR-BDF2 implicit schemes analyzed in
Section 3 and Section 4 of Fabien Le Floc'h, *Instabilities of explicit finite difference schemes
with ghost points on the diffusion equation* (`arXiv:2308.04629v2`).

## Main declarations

- **Crank–Nicolson (2-stage Lobatto trapezoidal collocation tableau)**:
  - `ButcherTableau.crankNicolsonTableau`, `ButcherTableau.crankNicolsonTableau_def`,
    `ButcherTableau.crankNicolsonTableau_eq_explicit`,
    `ButcherTableau.crankNicolsonTableau_isNodeConsistent`,
    `ButcherTableau.crankNicolsonTableau_isDiagonallyImplicit`,
    `ButcherTableau.not_crankNicolsonTableau_isExplicit`,
    `ButcherTableau.crankNicolsonTableau_isStifflyAccurate`,
    `ButcherTableau.crankNicolsonTableau_isOrderTwo`,
    `ButcherTableau.not_crankNicolsonTableau_isOrderThree`.
  - `ButcherTableau.det_crankNicolsonTableau_stabilityPencil`,
    `ButcherTableau.crankNicolsonTableau_stabilityFunction`,
    `ButcherTableau.crankNicolsonTableau_isAStable`,
    `ButcherTableau.not_crankNicolsonTableau_isLStable`.
  - `ButcherTableau.crankNicolsonTableau_stabilityFunction_ofReal`,
    `ButcherTableau.crankNicolson_real_mem_Ioo_neg_one_zero`,
    `ButcherTableau.crankNicolsonTableau_stabilityFunction_pow_sign_alternation`,
    `ButcherTableau.tendsto_crankNicolsonTableau_stabilityFunction_atBot`,
    `ButcherTableau.crankNicolson_real_mem_Icc_zero_one`.
- **Matrix Crank–Nicolson positivity and 1D tridiagonal monotonicity preservation**:
  - `NumericalAnalysis.one_add_half_smul_nonneg`, `NumericalAnalysis.isUnit_one_sub_half_smul`,
    `NumericalAnalysis.inv_one_sub_half_smul_nonneg`, `NumericalAnalysis.crankNicolsonPropagator`,
    `NumericalAnalysis.one_sub_half_smul_mulVec_crankNicolsonPropagator`,
    `NumericalAnalysis.isStageSolution_crankNicolsonTableau_propagator`,
    `NumericalAnalysis.crankNicolsonPropagator_nonneg`,
    `NumericalAnalysis.crankNicolsonPropagator_mulVec_mono`,
    `NumericalAnalysis.crankNicolsonPropagator_mulVec_const`.
  - `NumericalAnalysis.monotone_inv_one_sub_half_smul_mulVec`,
    `NumericalAnalysis.monotone_one_add_half_smul_mulVec`,
    `NumericalAnalysis.monotone_crankNicolsonPropagator_mulVec_of_adj_le_two`,
    `NumericalAnalysis.monotone_crankNicolsonPropagator_mulVec_of_diag_ge_neg_one`,
    `NumericalAnalysis.monotone_crankNicolsonPropagator_mulVec_diffusion`,
    `NumericalAnalysis.monotone_iterate_crankNicolsonPropagator_mulVec_diffusion`,
    `NumericalAnalysis.exists_diffusion_oneTouch_monotone_iterate`.
- **TR-BDF2 (3-stage 2nd-order $L$-stable ESDIRK tableau)**:
  - `ButcherTableau.trbdf2Gamma`, `ButcherTableau.trbdf2Gamma_eq_two_mul_dirk2Nu`,
    `ButcherTableau.trbdf2Gamma_pos`, `ButcherTableau.trbdf2Gamma_lt_one`,
    `ButcherTableau.trbdf2Weight`, `ButcherTableau.trbdf2Weight_eq_sqrt_two_div_four`,
    `ButcherTableau.trbdf2Tableau`.
  - `ButcherTableau.isStageSolution_trbdf2Tableau_iff_substeps`,
    `ButcherTableau.trbdf2Tableau_stageOut_eq_last`.
  - `ButcherTableau.trbdf2Tableau_isNodeConsistent`,
    `ButcherTableau.trbdf2Tableau_isDiagonallyImplicit`,
    `ButcherTableau.trbdf2Tableau_matrix_zero_eq_zero`,
    `ButcherTableau.not_trbdf2Tableau_isExplicit`,
    `ButcherTableau.trbdf2Tableau_isStifflyAccurate`,
    `ButcherTableau.trbdf2Tableau_isOrderTwo`,
    `ButcherTableau.not_trbdf2Tableau_isOrderThree`.
  - `ButcherTableau.det_trbdf2Tableau_stabilityPencil`,
    `ButcherTableau.trbdf2Tableau_stabilityFunction`,
    `ButcherTableau.trbdf2Tableau_stabilityFunction_eq_dirk2Tableau`,
    `ButcherTableau.trbdf2Tableau_isAStable`, `ButcherTableau.trbdf2Tableau_isLStable`,
    `ButcherTableau.tendsto_trbdf2Tableau_stabilityFunction_atBot`,
    `ButcherTableau.norm_trbdf2Tableau_stabilityFunction_ofReal_le`.

## Source correspondence

- `explicit_ghost.tex` (`arXiv:2308.04629v2`):
  - Section 3 (`lines 187–202`, Figures `\label{fig:cn}` and `\label{fig:trbdf2}`):
    on-grid Crank–Nicolson monotonicity preservation
    (`monotone_crankNicolsonPropagator_mulVec_diffusion`,
    `monotone_iterate_crankNicolsonPropagator_mulVec_diffusion`), stiff negative-eigenvalue sign
    alternation (`crankNicolson_real_mem_Ioo_neg_one_zero`,
    `crankNicolsonTableau_stabilityFunction_pow_sign_alternation`,
    `tendsto_crankNicolsonTableau_stabilityFunction_atBot`), and TR-BDF2 $L$-stability and rapid
    stiff damping (`trbdf2Tableau_isLStable`, `tendsto_trbdf2Tableau_stabilityFunction_atBot`,
    `norm_trbdf2Tableau_stabilityFunction_ofReal_le`).
  - Section 4 (`lines 209–210`): contrast between the $A$-stable but non-$L$-stable Crank–Nicolson
    scheme (`crankNicolsonTableau_isAStable`, `not_crankNicolsonTableau_isLStable`) and $L$-stable
    implicit schemes such as TR-BDF2 (`trbdf2Tableau_isAStable`, `trbdf2Tableau_isLStable`).

## Formalization Notes

None.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2308_04629

open ButcherTableau

/-! ### Real Negative-Ray Coboundedness Helper -/

private lemma tendsto_ofReal_atBot_cobounded :
    Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atBot (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -x) Filter.atBot Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop
  refine hneg.congr' ?_
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx]

/-! ### Crank–Nicolson (2-Stage Lobatto Trapezoidal Collocation Tableau) -/

section CrankNicolson

/-- The 2-stage Crank–Nicolson (trapezoidal Lobatto) Runge–Kutta Butcher tableau, defined as the
collocation tableau on nodes `![0, 1]`. -/
noncomputable def crankNicolsonTableau : ButcherTableau 2 :=
  ButcherTableau.collocation ![(0 : ℝ), 1]

/-- Definitional unfolding of `crankNicolsonTableau`. -/
theorem crankNicolsonTableau_def :
    crankNicolsonTableau = ButcherTableau.collocation ![(0 : ℝ), 1] := by rfl

/-- Explicit matrix, weight, and node representation of `ButcherTableau.crankNicolsonTableau`. -/
theorem crankNicolsonTableau_eq_explicit :
    crankNicolsonTableau =
      ⟨Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 0 else (1 / 2 : ℝ),
        ![(1 / 2 : ℝ), 1 / 2], ![(0 : ℝ), 1]⟩ := by
  rw [crankNicolsonTableau_def, collocation_trapezoidal]

@[simp, grind =] lemma crankNicolsonTableau_matrix_zero (j : Fin 2) :
    crankNicolsonTableau.matrix 0 j = 0 := by
  rw [crankNicolsonTableau_eq_explicit]
  simp

@[simp, grind =] lemma crankNicolsonTableau_matrix_one (j : Fin 2) :
    crankNicolsonTableau.matrix 1 j = 1 / 2 := by
  rw [crankNicolsonTableau_eq_explicit]
  simp

@[simp, grind =] lemma crankNicolsonTableau_weights (j : Fin 2) :
    crankNicolsonTableau.weights j = 1 / 2 := by
  rw [crankNicolsonTableau_eq_explicit]
  fin_cases j <;> simp

@[simp, grind =] lemma crankNicolsonTableau_nodes_zero :
    crankNicolsonTableau.nodes 0 = 0 := by
  rw [crankNicolsonTableau_eq_explicit]
  simp

@[simp, grind =] lemma crankNicolsonTableau_nodes_one :
    crankNicolsonTableau.nodes 1 = 1 := by
  rw [crankNicolsonTableau_eq_explicit]
  simp

/-- `crankNicolsonTableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem crankNicolsonTableau_isNodeConsistent : crankNicolsonTableau.IsNodeConsistent := by
  rw [crankNicolsonTableau_def]
  refine collocation_isNodeConsistent fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all

/-- `crankNicolsonTableau` is diagonally implicit (`a_{ij} = 0` for `i < j`). -/
theorem crankNicolsonTableau_isDiagonallyImplicit :
    crankNicolsonTableau.IsDiagonallyImplicit := by
  rw [isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `crankNicolsonTableau` is not an explicit Runge–Kutta tableau (`a_{11} = 1 / 2 ≠ 0`). -/
theorem not_crankNicolsonTableau_isExplicit : ¬ crankNicolsonTableau.IsExplicit := by
  rw [isExplicit_iff]
  intro h
  have h11 := h 1 1 le_rfl
  norm_num at h11

/-- `crankNicolsonTableau` is stiffly accurate (`a_{1j} = b_j`). -/
theorem crankNicolsonTableau_isStifflyAccurate : crankNicolsonTableau.IsStifflyAccurate := by
  rw [crankNicolsonTableau_def]
  exact collocation_trapezoidal_isStifflyAccurate

/-- `crankNicolsonTableau` satisfies the classical order-2 Butcher conditions. -/
theorem crankNicolsonTableau_isOrderTwo : crankNicolsonTableau.IsOrderTwo := by
  rw [crankNicolsonTableau_def]
  exact collocation_trapezoidal_isOrderTwo

/-- `crankNicolsonTableau` violates the classical order-3 Butcher conditions. -/
theorem not_crankNicolsonTableau_isOrderThree : ¬ crankNicolsonTableau.IsOrderThree := by
  rw [crankNicolsonTableau_def]
  exact not_collocation_trapezoidal_isOrderThree

/-- Determinant of the `crankNicolsonTableau` stability pencil:
`det(I₂ - z A_ℂ) = 1 - z / 2` for every `z : ℂ`. -/
theorem det_crankNicolsonTableau_stabilityPencil (z : ℂ) :
    (crankNicolsonTableau.stabilityPencil z).det = 1 - z / 2 := by
  rw [Matrix.det_fin_two]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    crankNicolsonTableau_matrix_zero, crankNicolsonTableau_matrix_one]
  norm_num
  ring

/-- Explicit Padé `(1, 1)` rational stability function `R(z) = (1 + z / 2) / (1 - z / 2)` for
`crankNicolsonTableau` whenever `1 - z / 2 ≠ 0`. -/
theorem crankNicolsonTableau_stabilityFunction {z : ℂ} (hz : 1 - z / 2 ≠ 0) :
    crankNicolsonTableau.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  have hdet : (crankNicolsonTableau.stabilityPencil z).det ≠ 0 := by
    rwa [det_crankNicolsonTableau_stabilityPencil]
  rw [crankNicolsonTableau.stabilityFunction_eq_det_div hdet,
    det_crankNicolsonTableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, complexWeights_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue,
    crankNicolsonTableau_matrix_zero, crankNicolsonTableau_matrix_one,
    crankNicolsonTableau_weights]
  norm_num
  ring

/-- `crankNicolsonTableau` is $A$-stable: its stability pencil is nonsingular and
`‖R(z)‖ ≤ 1` throughout the closed left half-plane `z.re ≤ 0`. -/
theorem crankNicolsonTableau_isAStable : crankNicolsonTableau.IsAStable := by
  rw [isAStable_iff]
  intro z hz
  have hre : 0 < (1 - z / 2).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  have hne : 1 - z / 2 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hdet : (crankNicolsonTableau.stabilityPencil z).det ≠ 0 := by
    rwa [det_crankNicolsonTableau_stabilityPencil]
  refine ⟨hdet, ?_⟩
  rw [crankNicolsonTableau_stabilityFunction hne, norm_div,
    div_le_one (norm_pos_iff.mpr hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  nlinarith

/-- Real-axis evaluation of `crankNicolsonTableau.stabilityFunction` for `x < 2`. -/
theorem crankNicolsonTableau_stabilityFunction_ofReal {x : ℝ} (hx : x < 2) :
    crankNicolsonTableau.stabilityFunction (x : ℂ) =
      (((1 + x / 2) / (1 - x / 2) : ℝ) : ℂ) := by
  have hne_real : 1 - x / 2 ≠ 0 := by linarith
  have hne : 1 - (x : ℂ) / 2 ≠ 0 := by
    have hcast : (1 : ℂ) - (x : ℂ) / 2 = ((1 - x / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hne_real
  rw [crankNicolsonTableau_stabilityFunction hne]
  push_cast
  ring

/-- For stiff negative real modes `x < -2`, the Crank–Nicolson amplification factor lies strictly
in `(-1, 0)`. -/
theorem crankNicolson_real_mem_Ioo_neg_one_zero {x : ℝ} (hx : x < -2) :
    -1 < (1 + x / 2) / (1 - x / 2) ∧ (1 + x / 2) / (1 - x / 2) < 0 := by
  have hden : 0 < 1 - x / 2 := by linarith
  refine ⟨(lt_div_iff₀ hden).mpr (by linarith), div_neg_of_neg_of_pos (by linarith) hden⟩

/-- Stiff sign alternation on powers: for every real mode `x < -2` and step count `k : ℕ`,
`crankNicolsonTableau.stabilityFunction (x : ℂ) ^ k` is real and has strict sign `(-1) ^ k`. -/
theorem crankNicolsonTableau_stabilityFunction_pow_sign_alternation {x : ℝ} (hx : x < -2)
    (k : ℕ) :
    0 < (-1 : ℝ) ^ k * ((1 + x / 2) / (1 - x / 2)) ^ k ∧
      crankNicolsonTableau.stabilityFunction (x : ℂ) ^ k =
        ((((1 + x / 2) / (1 - x / 2)) ^ k : ℝ) : ℂ) := by
  have hbounds := crankNicolson_real_mem_Ioo_neg_one_zero hx
  refine ⟨?_, ?_⟩
  · rw [← mul_pow]
    exact pow_pos (by linarith [hbounds.2]) k
  · rw [crankNicolsonTableau_stabilityFunction_ofReal (by linarith), Complex.ofReal_pow]

/-- Along stiff negative real modes `x → -∞`, the Crank–Nicolson amplification factor converges to
`-1` (no asymptotic damping of stiff boundary oscillations). -/
theorem tendsto_crankNicolsonTableau_stabilityFunction_atBot :
    Filter.Tendsto (fun x : ℝ ↦ crankNicolsonTableau.stabilityFunction (x : ℂ))
      Filter.atBot (𝓝 (-1 : ℂ)) := by
  have hden_top : Filter.Tendsto (fun x : ℝ ↦ 1 - x / 2) Filter.atBot Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ -x) Filter.atBot Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (-x) * (1 / 2 : ℝ)) Filter.atBot Filter.atTop :=
      h1.atTop_mul_const (by norm_num)
    have h3 :
        Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) + (-x) * (1 / 2 : ℝ)) Filter.atBot Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atBot (1 : ℝ) h2
    exact h3.congr fun x ↦ by ring
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 - x / 2)⁻¹) Filter.atBot (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden_top
  have hreal : Filter.Tendsto (fun x : ℝ ↦ -1 + 2 * (1 - x / 2)⁻¹) Filter.atBot (𝓝 (-1 : ℝ)) := by
    simpa using (hinv.const_mul (2 : ℝ)).const_add (-1 : ℝ)
  have hcomp :
      Filter.Tendsto (fun x : ℝ ↦ ((-1 + 2 * (1 - x / 2)⁻¹ : ℝ) : ℂ))
        Filter.atBot (𝓝 (-1 : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp hreal
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot (2 : ℝ)] with x hx
  rw [crankNicolsonTableau_stabilityFunction_ofReal hx]
  congr 1
  have hne : 1 - x / 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- `crankNicolsonTableau` is not $L$-stable (`R(x) → -1 ≠ 0` as `x → -∞`). -/
theorem not_crankNicolsonTableau_isLStable : ¬ crankNicolsonTableau.IsLStable := by
  rw [isLStable_iff]
  intro ⟨_, hlim⟩
  have hzero :
      Filter.Tendsto (fun x : ℝ ↦ crankNicolsonTableau.stabilityFunction (x : ℂ))
        Filter.atBot (𝓝 (0 : ℂ)) :=
    hlim.comp tendsto_ofReal_atBot_cobounded
  have heq : (-1 : ℂ) = 0 :=
    tendsto_nhds_unique tendsto_crankNicolsonTableau_stabilityFunction_atBot hzero
  norm_num at heq

/-- Non-stiff scalar positivity: for `-2 ≤ x ≤ 0`, the Crank–Nicolson amplification factor
`(1 + x / 2) / (1 - x / 2)` lies in `[0, 1]`. -/
theorem crankNicolson_real_mem_Icc_zero_one {x : ℝ} (hx_lo : -2 ≤ x) (hx_hi : x ≤ 0) :
    0 ≤ (1 + x / 2) / (1 - x / 2) ∧ (1 + x / 2) / (1 - x / 2) ≤ 1 := by
  have hden : 0 < 1 - x / 2 := by linarith
  exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

end CrankNicolson

/-! ### TR-BDF2 (3-Stage Second-Order $L$-Stable ESDIRK Tableau) -/

section TRBDF2

/-- Intermediate substep abscissa `γ = 2 - √2` of the TR-BDF2 scheme. -/
noncomputable def trbdf2Gamma : ℝ := 2 - Real.sqrt 2

/-- Definitional unfolding of `trbdf2Gamma`. -/
theorem trbdf2Gamma_def : trbdf2Gamma = 2 - Real.sqrt 2 := by rfl

/-- Relation `trbdf2Gamma = 2 * dirk2Nu` expressing the TR-BDF2 split point as twice the SDIRK2
diagonal parameter `ν = 1 - √2 / 2`. -/
theorem trbdf2Gamma_eq_two_mul_dirk2Nu : trbdf2Gamma = 2 * dirk2Nu := by
  rw [trbdf2Gamma_def, dirk2Nu_def]
  ring

/-- Strict positivity `0 < trbdf2Gamma`. -/
theorem trbdf2Gamma_pos : 0 < trbdf2Gamma := by
  rw [trbdf2Gamma_eq_two_mul_dirk2Nu]
  linarith [dirk2Nu_pos]

/-- Strict upper bound `trbdf2Gamma < 1` (`γ ∈ (0, 1)`). -/
theorem trbdf2Gamma_lt_one : trbdf2Gamma < 1 := by
  rw [trbdf2Gamma_eq_two_mul_dirk2Nu]
  linarith [dirk2Nu_lt_one_third]

/-- Equal first and second quadrature weight `w = (1 - dirk2Nu) / 2` of the TR-BDF2 tableau. -/
noncomputable def trbdf2Weight : ℝ := (1 - dirk2Nu) / 2

/-- Definitional unfolding of `trbdf2Weight`. -/
theorem trbdf2Weight_def : trbdf2Weight = (1 - dirk2Nu) / 2 := by rfl

/-- Closed-form radical expression `trbdf2Weight = √2 / 4`. -/
theorem trbdf2Weight_eq_sqrt_two_div_four : trbdf2Weight = Real.sqrt 2 / 4 := by
  rw [trbdf2Weight_def, dirk2Nu_def]
  ring

/-- Strict positivity `0 < trbdf2Weight`. -/
theorem trbdf2Weight_pos : 0 < trbdf2Weight := by
  rw [trbdf2Weight_def]
  linarith [dirk2Nu_lt_one_third]

/-- The 3-stage, 2nd-order $L$-stable stiffly accurate ESDIRK Butcher tableau for TR-BDF2 with
nodes `![0, trbdf2Gamma, 1]`, matrix rows `(0, 0, 0)`, `(dirk2Nu, dirk2Nu, 0)`, and
`(trbdf2Weight, trbdf2Weight, dirk2Nu)`, and weights `![trbdf2Weight, trbdf2Weight, dirk2Nu]`. -/
noncomputable def trbdf2Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => dirk2Nu
    | 1, 1 => dirk2Nu
    | 2, 0 => trbdf2Weight
    | 2, 1 => trbdf2Weight
    | 2, 2 => dirk2Nu
    | _, _ => 0
  weights := ![trbdf2Weight, trbdf2Weight, dirk2Nu]
  nodes := ![0, trbdf2Gamma, 1]

/-- Definitional unfolding of `trbdf2Tableau`. -/
theorem trbdf2Tableau_def :
    trbdf2Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => dirk2Nu
          | 1, 1 => dirk2Nu
          | 2, 0 => trbdf2Weight
          | 2, 1 => trbdf2Weight
          | 2, 2 => dirk2Nu
          | _, _ => 0,
        ![trbdf2Weight, trbdf2Weight, dirk2Nu],
        ![0, trbdf2Gamma, 1]⟩ := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_zero (j : Fin 3) :
    trbdf2Tableau.matrix 0 j = 0 := by
  fin_cases j <;> rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_one_zero :
    trbdf2Tableau.matrix 1 0 = dirk2Nu := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_one_one :
    trbdf2Tableau.matrix 1 1 = dirk2Nu := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_one_two :
    trbdf2Tableau.matrix 1 2 = 0 := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_two_zero :
    trbdf2Tableau.matrix 2 0 = trbdf2Weight := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_two_one :
    trbdf2Tableau.matrix 2 1 = trbdf2Weight := by rfl

@[simp, grind =] theorem trbdf2Tableau_matrix_two_two :
    trbdf2Tableau.matrix 2 2 = dirk2Nu := by rfl

@[simp, grind =] theorem trbdf2Tableau_weights_zero :
    trbdf2Tableau.weights 0 = trbdf2Weight := by rfl

@[simp, grind =] theorem trbdf2Tableau_weights_one :
    trbdf2Tableau.weights 1 = trbdf2Weight := by rfl

@[simp, grind =] theorem trbdf2Tableau_weights_two :
    trbdf2Tableau.weights 2 = dirk2Nu := by rfl

@[simp, grind =] theorem trbdf2Tableau_nodes_zero :
    trbdf2Tableau.nodes 0 = 0 := by rfl

@[simp, grind =] theorem trbdf2Tableau_nodes_one :
    trbdf2Tableau.nodes 1 = trbdf2Gamma := by rfl

@[simp, grind =] theorem trbdf2Tableau_nodes_two :
    trbdf2Tableau.nodes 2 = 1 := by rfl

/-- The first row of `trbdf2Tableau.matrix` vanishes identically (explicit first ESDIRK stage). -/
theorem trbdf2Tableau_matrix_zero_eq_zero : trbdf2Tableau.matrix 0 = 0 := by
  ext j
  exact trbdf2Tableau_matrix_zero j

/-- `trbdf2Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem trbdf2Tableau_isNodeConsistent : trbdf2Tableau.IsNodeConsistent := by
  rw [isNodeConsistent_iff]
  intro i
  fin_cases i
  · simp
  · simp [Fin.sum_univ_three, trbdf2Gamma_eq_two_mul_dirk2Nu]
    ring
  · simp [Fin.sum_univ_three, trbdf2Weight_def]

/-- `trbdf2Tableau` is diagonally implicit (`a_{ij} = 0` for `i < j`). -/
theorem trbdf2Tableau_isDiagonallyImplicit : trbdf2Tableau.IsDiagonallyImplicit := by
  rw [isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `trbdf2Tableau` is not explicit (`a_{11} = dirk2Nu ≠ 0`). -/
theorem not_trbdf2Tableau_isExplicit : ¬ trbdf2Tableau.IsExplicit := by
  rw [isExplicit_iff]
  intro h
  have h11 := h 1 1 le_rfl
  simp only [trbdf2Tableau_matrix_one_one] at h11
  exact dirk2Nu_ne_zero h11

/-- `trbdf2Tableau` is stiffly accurate (`a_{2j} = b_j` for all `j : Fin 3`). -/
theorem trbdf2Tableau_isStifflyAccurate : trbdf2Tableau.IsStifflyAccurate := by
  rw [isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- `trbdf2Tableau` satisfies the classical order-2 Butcher conditions. -/
theorem trbdf2Tableau_isOrderTwo : trbdf2Tableau.IsOrderTwo := by
  rw [isOrderTwo_iff, isOrderOne_iff]
  simp only [Fin.sum_univ_three, trbdf2Tableau_weights_zero, trbdf2Tableau_weights_one,
    trbdf2Tableau_weights_two, trbdf2Tableau_nodes_zero, trbdf2Tableau_nodes_one,
    trbdf2Tableau_nodes_two, trbdf2Weight_def, trbdf2Gamma_eq_two_mul_dirk2Nu]
  refine ⟨by ring, ?_⟩
  linear_combination -dirk2Nu_sq

/-- `trbdf2Tableau` does not satisfy the classical order-3 Butcher conditions. -/
theorem not_trbdf2Tableau_isOrderThree : ¬ trbdf2Tableau.IsOrderThree := by
  rw [isOrderThree_iff]
  intro h
  have h3 := h.2.1
  simp only [Fin.sum_univ_three, trbdf2Tableau_weights_zero, trbdf2Tableau_weights_one,
    trbdf2Tableau_weights_two, trbdf2Tableau_nodes_zero, trbdf2Tableau_nodes_one,
    trbdf2Tableau_nodes_two, trbdf2Weight_def, trbdf2Gamma_eq_two_mul_dirk2Nu] at h3
  have hnu : dirk2Nu = 1 / 3 := by
    linear_combination -(1 / 2 : ℝ) * h3 + (-dirk2Nu - 1) * dirk2Nu_sq
  linarith [dirk2Nu_lt_one_third]

private lemma trbdf2_bdf2_coeff_diff :
    1 / (trbdf2Gamma * (2 - trbdf2Gamma)) -
      (1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma)) = 1 := by
  have hγ0 : trbdf2Gamma ≠ 0 := trbdf2Gamma_pos.ne'
  have h2γ : 2 - trbdf2Gamma ≠ 0 := by linarith [trbdf2Gamma_lt_one]
  field_simp [hγ0, h2γ]
  ring

private lemma trbdf2_bdf2_coeff_tr :
    1 / (trbdf2Gamma * (2 - trbdf2Gamma)) * dirk2Nu = trbdf2Weight := by
  have hγ0 : trbdf2Gamma ≠ 0 := trbdf2Gamma_pos.ne'
  have h2γ : 2 - trbdf2Gamma ≠ 0 := by linarith [trbdf2Gamma_lt_one]
  have hprod : trbdf2Gamma * (2 - trbdf2Gamma) * trbdf2Weight = dirk2Nu := by
    rw [trbdf2Gamma_def, trbdf2Weight_eq_sqrt_two_div_four, dirk2Nu_def]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 4 : ℝ) * Real.sqrt 2 * hsq + (1 / 2 : ℝ) * hsq
  field_simp [hγ0, h2γ]
  exact hprod.symm

private lemma trbdf2_bdf2_coeff_imp :
    (1 - trbdf2Gamma) / (2 - trbdf2Gamma) = dirk2Nu := by
  have h2γ : 2 - trbdf2Gamma ≠ 0 := by linarith [trbdf2Gamma_lt_one]
  have hprod : (2 - trbdf2Gamma) * dirk2Nu = 1 - trbdf2Gamma := by
    rw [trbdf2Gamma_def, dirk2Nu_def]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 2 : ℝ) * hsq
  field_simp [h2γ]
  exact hprod.symm

private lemma trbdf2_substep_linear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (y₀ f0 f1 f2 : E) :
    y₀ + h • (trbdf2Weight • f0 + trbdf2Weight • f1 + dirk2Nu • f2) =
      (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • (y₀ + (trbdf2Gamma * h / 2) • (f0 + f1)) -
        ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ +
        ((1 - trbdf2Gamma) / (2 - trbdf2Gamma) * h) • f2 := by
  have hγ_half : trbdf2Gamma * h / 2 = h * dirk2Nu := by
    rw [trbdf2Gamma_eq_two_mul_dirk2Nu]; ring
  have hc1 : 1 / (trbdf2Gamma * (2 - trbdf2Gamma)) * (h * dirk2Nu) = h * trbdf2Weight := by
    linear_combination h * trbdf2_bdf2_coeff_tr
  have hc2 : dirk2Nu * h = h * dirk2Nu := mul_comm _ _
  have hy₀ :
      (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ -
          ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ = y₀ := by
    rw [← sub_smul, trbdf2_bdf2_coeff_diff, one_smul]
  rw [hγ_half, trbdf2_bdf2_coeff_imp]
  simp only [smul_add, smul_smul]
  rw [hc1, hc2]
  calc
    y₀ + ((h * trbdf2Weight) • f0 + (h * trbdf2Weight) • f1 + (h * dirk2Nu) • f2)
        = ((1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ -
            ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀) +
          ((h * trbdf2Weight) • f0 + (h * trbdf2Weight) • f1 + (h * dirk2Nu) • f2) := by
            rw [hy₀]
    _ = ((1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ +
          ((h * trbdf2Weight) • f0 + (h * trbdf2Weight) • f1)) -
        ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ +
        (h * dirk2Nu) • f2 := by abel

/-- **Equivalence of TR-BDF2 two-substep formulation and ESDIRK stage system**: in any real
normed space `E`, `Y : Fin 3 → E` solves `trbdf2Tableau.IsStageSolution f h y₀ Y` if and only if
`Y 0 = y₀`, `Y 1` satisfies the trapezoidal substep on `[0, γ h]`, and `Y 2` satisfies the
non-uniform BDF2 substep on `[0, γ h, h]`. -/
theorem isStageSolution_trbdf2Tableau_iff_substeps {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin 3 → E} :
    trbdf2Tableau.IsStageSolution f h y₀ Y ↔
      Y 0 = y₀ ∧
        Y 1 = y₀ + (trbdf2Gamma * h / 2) • (f y₀ + f (Y 1)) ∧
        Y 2 =
          (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • Y 1 -
            ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ +
            ((1 - trbdf2Gamma) / (2 - trbdf2Gamma) * h) • f (Y 2) := by
  rw [isStageSolution_iff_forall]
  have hγ_half : trbdf2Gamma * h / 2 = h * dirk2Nu := by
    rw [trbdf2Gamma_eq_two_mul_dirk2Nu]; ring
  constructor
  · intro hY
    have h0 : Y 0 = y₀ := by
      have := hY 0
      simpa using this.symm
    have h1 : Y 1 = y₀ + (trbdf2Gamma * h / 2) • (f y₀ + f (Y 1)) := by
      have h1_stage := (hY 1).symm
      rw [Fin.sum_univ_three, trbdf2Tableau_matrix_one_zero, trbdf2Tableau_matrix_one_one,
        trbdf2Tableau_matrix_one_two, zero_smul, add_zero, h0, ← smul_add, smul_smul,
        ← hγ_half] at h1_stage
      exact h1_stage
    have h2 : Y 2 =
        (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • Y 1 -
          ((1 - trbdf2Gamma) ^ 2 / (trbdf2Gamma * (2 - trbdf2Gamma))) • y₀ +
          ((1 - trbdf2Gamma) / (2 - trbdf2Gamma) * h) • f (Y 2) := by
      have h2_stage := (hY 2).symm
      rw [Fin.sum_univ_three, trbdf2Tableau_matrix_two_zero, trbdf2Tableau_matrix_two_one,
        trbdf2Tableau_matrix_two_two, h0] at h2_stage
      have hlin := trbdf2_substep_linear_eq h y₀ (f y₀) (f (Y 1)) (f (Y 2))
      have hsub :
          (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) •
              (y₀ + (trbdf2Gamma * h / 2) • (f y₀ + f (Y 1))) =
            (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • Y 1 :=
        congr_arg _ h1.symm
      rw [hsub] at hlin
      exact h2_stage.trans hlin
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · change y₀ + h • ∑ j : Fin 3, trbdf2Tableau.matrix 0 j • f (Y j) = Y 0
      simp [h0]
    · change y₀ + h • ∑ j : Fin 3, trbdf2Tableau.matrix 1 j • f (Y j) = Y 1
      rw [Fin.sum_univ_three, trbdf2Tableau_matrix_one_zero, trbdf2Tableau_matrix_one_one,
        trbdf2Tableau_matrix_one_two, zero_smul, add_zero, h0, ← smul_add, smul_smul, ← hγ_half]
      exact h1.symm
    · change y₀ + h • ∑ j : Fin 3, trbdf2Tableau.matrix 2 j • f (Y j) = Y 2
      rw [Fin.sum_univ_three, trbdf2Tableau_matrix_two_zero, trbdf2Tableau_matrix_two_one,
        trbdf2Tableau_matrix_two_two, h0]
      have hlin := trbdf2_substep_linear_eq h y₀ (f y₀) (f (Y 1)) (f (Y 2))
      have hsub :
          (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) •
              (y₀ + (trbdf2Gamma * h / 2) • (f y₀ + f (Y 1))) =
            (1 / (trbdf2Gamma * (2 - trbdf2Gamma))) • Y 1 :=
        congr_arg _ h1.symm
      rw [hsub] at hlin
      exact hlin.trans h2.symm

/-- For any TR-BDF2 stage solution `Y` in a real normed space `E`, the Runge–Kutta step output
`stageOut` coincides directly with the final BDF2 substep state `Y 2`. -/
theorem trbdf2Tableau_stageOut_eq_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin 3 → E}
    (hY : trbdf2Tableau.IsStageSolution f h y₀ Y) :
    trbdf2Tableau.stageOut f h y₀ Y = Y 2 :=
  stageOut_eq_last_of_isStageSolution trbdf2Tableau_isStifflyAccurate hY

/-- Determinant of the `trbdf2Tableau` stability pencil:
`det(I₃ - z A_ℂ) = (1 - dirk2Nu * z) ^ 2` for every `z : ℂ`. -/
theorem det_trbdf2Tableau_stabilityPencil (z : ℂ) :
    (trbdf2Tableau.stabilityPencil z).det = (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue, trbdf2Tableau_matrix_zero,
    trbdf2Tableau_matrix_one_zero, trbdf2Tableau_matrix_one_one, trbdf2Tableau_matrix_one_two,
    trbdf2Tableau_matrix_two_zero, trbdf2Tableau_matrix_two_one, trbdf2Tableau_matrix_two_two]
  norm_num
  ring

/-- Explicit rational stability function
`R(z) = (1 + (1 - 2 * dirk2Nu) * z) / (1 - dirk2Nu * z) ^ 2` for `trbdf2Tableau` whenever
`1 - dirk2Nu * z ≠ 0`. -/
theorem trbdf2Tableau_stabilityFunction {z : ℂ} (hz : 1 - (dirk2Nu : ℂ) * z ≠ 0) :
    trbdf2Tableau.stabilityFunction z =
      (1 + (1 - 2 * (dirk2Nu : ℂ)) * z) / (1 - (dirk2Nu : ℂ) * z) ^ 2 := by
  have hdet : (trbdf2Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_trbdf2Tableau_stabilityPencil]
    exact pow_ne_zero 2 hz
  rw [trbdf2Tableau.stabilityFunction_eq_det_div hdet, det_trbdf2Tableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, complexWeights_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue,
    trbdf2Tableau_matrix_zero, trbdf2Tableau_matrix_one_zero, trbdf2Tableau_matrix_one_one,
    trbdf2Tableau_matrix_one_two, trbdf2Tableau_matrix_two_zero, trbdf2Tableau_matrix_two_one,
    trbdf2Tableau_matrix_two_two, trbdf2Tableau_weights_zero, trbdf2Tableau_weights_one,
    trbdf2Tableau_weights_two, trbdf2Weight_def]
  norm_num
  ring

/-- Exact global identity of linear stability functions on `ℂ`:
`trbdf2Tableau.stabilityFunction = dirk2Tableau.stabilityFunction`. -/
theorem trbdf2Tableau_stabilityFunction_eq_dirk2Tableau :
    trbdf2Tableau.stabilityFunction = dirk2Tableau.stabilityFunction := by
  funext z
  by_cases hz : 1 - (dirk2Nu : ℂ) * z = 0
  · have hd1 : (trbdf2Tableau.stabilityPencil z).det = 0 := by
      rw [det_trbdf2Tableau_stabilityPencil, hz, sq, mul_zero]
    have hd2 : (dirk2Tableau.stabilityPencil z).det = 0 := by
      rw [det_dirk2Tableau_stabilityPencil, hz, sq, mul_zero]
    rw [stabilityFunction_of_det_eq_zero _ hd1, stabilityFunction_of_det_eq_zero _ hd2]
  · rw [trbdf2Tableau_stabilityFunction hz, dirk2Tableau_stabilityFunction hz]

/-- `trbdf2Tableau` is $A$-stable. -/
theorem trbdf2Tableau_isAStable : trbdf2Tableau.IsAStable := by
  rw [isAStable_iff]
  intro z hz
  have hdirk := isAStable_iff.mp dirk2Tableau_isAStable z hz
  refine ⟨?_, ?_⟩
  · rw [det_trbdf2Tableau_stabilityPencil, ← det_dirk2Tableau_stabilityPencil]
    exact hdirk.1
  · rw [trbdf2Tableau_stabilityFunction_eq_dirk2Tableau]
    exact hdirk.2

/-- `trbdf2Tableau` is $L$-stable (`IsAStable` and `R(z) → 0` as `|z| → ∞`). -/
theorem trbdf2Tableau_isLStable : trbdf2Tableau.IsLStable := by
  rw [isLStable_iff, trbdf2Tableau_stabilityFunction_eq_dirk2Tableau]
  exact ⟨trbdf2Tableau_isAStable, (isLStable_iff.mp dirk2Tableau_isLStable).2⟩

/-- Stiff negative-mode damping: along `x → -∞` on the negative real axis,
`trbdf2Tableau.stabilityFunction (x : ℂ) → 0`. -/
theorem tendsto_trbdf2Tableau_stabilityFunction_atBot :
    Filter.Tendsto (fun x : ℝ ↦ trbdf2Tableau.stabilityFunction (x : ℂ))
      Filter.atBot (𝓝 (0 : ℂ)) :=
  (isLStable_iff.mp trbdf2Tableau_isLStable).2.comp tendsto_ofReal_atBot_cobounded

/-- Quantitative stiff damping bound on the non-positive real axis: for every `x ≤ 0`,
`‖trbdf2Tableau.stabilityFunction (x : ℂ)‖ ≤ 2 / (1 - dirk2Nu * x)`. -/
theorem norm_trbdf2Tableau_stabilityFunction_ofReal_le {x : ℝ} (hx : x ≤ 0) :
    ‖trbdf2Tableau.stabilityFunction (x : ℂ)‖ ≤ 2 / (1 - dirk2Nu * x) := by
  have hden_pos : 0 < 1 - dirk2Nu * x := by nlinarith [dirk2Nu_pos]
  have hne : 1 - (dirk2Nu : ℂ) * (x : ℂ) ≠ 0 := by
    have hcast : (1 : ℂ) - (dirk2Nu : ℂ) * (x : ℂ) = ((1 - dirk2Nu * x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [trbdf2Tableau_stabilityFunction hne]
  have hcast :
      (1 + (1 - 2 * (dirk2Nu : ℂ)) * (x : ℂ)) / (1 - (dirk2Nu : ℂ) * (x : ℂ)) ^ 2 =
        (((1 + (1 - 2 * dirk2Nu) * x) / (1 - dirk2Nu * x) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq,
    div_le_div_iff₀ (sq_pos_of_pos hden_pos) hden_pos]
  have h14 : 1 - 4 * dirk2Nu < 0 := by
    have hsqrt : 2 * Real.sqrt 2 < 3 := by
      have h8 : (2 * Real.sqrt 2) ^ 2 < 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have heq : 1 - 4 * dirk2Nu = 2 * Real.sqrt 2 - 3 := by rw [dirk2Nu_def]; ring
    linarith
  have habs : |1 + (1 - 2 * dirk2Nu) * x| ≤ 2 * (1 - dirk2Nu * x) := by
    rw [abs_le]
    constructor <;> nlinarith [dirk2Nu_pos, dirk2Nu_lt_one_third]
  nlinarith

end TRBDF2

/-! ### Matrix Crank–Nicolson Positivity and 1D Tridiagonal Monotonicity Preservation -/

section MatrixPositivity

/-- Explicit half-step positivity: if `A : Matrix (Fin n) (Fin n) ℝ` has non-negative off-diagonals
and diagonal entries bounded below by `-2`, then `1 + (1 / 2 : ℝ) • A` is entrywise
non-negative. -/
theorem one_add_half_smul_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hdiag : ∀ i, -2 ≤ A i i) (i j : Fin n) :
    0 ≤ (1 + (1 / 2 : ℝ) • A) i j := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ ↓reduceIte]
    linarith [hdiag i]
  · simp only [hij, ↓reduceIte, zero_add]
    linarith [hoff i j hij]

private lemma nonneg_of_one_sub_half_smul_mulVec_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j ≤ 0)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ ((1 - (1 / 2 : ℝ) • A) *ᵥ w) i) (i : Fin n) :
    0 ≤ w i := by
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ w ⟨i, Finset.mem_univ i⟩
  by_contra hlt
  push Not at hlt
  have hneg : w i₀ < 0 := lt_of_le_of_lt (hi₀_min i (Finset.mem_univ i)) hlt
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / 2 : ℝ) • A
  have hterm : ∀ j : Fin n, M i₀ j * w j ≤ M i₀ j * w i₀ := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; exact le_rfl
    · have hM_nonpos : M i₀ j ≤ 0 := by
        dsimp only [M]
        simp only [Matrix.sub_apply, Matrix.one_apply, Ne.symm hj, ↓reduceIte, Matrix.smul_apply,
          smul_eq_mul, zero_sub]
        linarith [hoff i₀ j (Ne.symm hj)]
      exact mul_le_mul_of_nonpos_left (hi₀_min j (Finset.mem_univ j)) hM_nonpos
  have hsum_le : ((1 - (1 / 2 : ℝ) • A) *ᵥ w) i₀ ≤ (∑ j : Fin n, M i₀ j) * w i₀ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hrow : 1 ≤ ∑ j : Fin n, M i₀ j := by
    have heq : (∑ j : Fin n, M i₀ j) = 1 - (1 / 2 : ℝ) * ∑ j : Fin n, A i₀ j := by
      dsimp only [M]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    linarith [hsum i₀]
  have hprod_lt : (∑ j : Fin n, M i₀ j) * w i₀ < 0 := by
    have hle : (∑ j : Fin n, M i₀ j) * w i₀ ≤ 1 * w i₀ :=
      mul_le_mul_of_nonpos_right hrow hneg.le
    linarith
  linarith [hw i₀]

/-- Implicit half-step invertibility ($M$-matrix property): if `A : Matrix (Fin n) (Fin n) ℝ` has
non-negative off-diagonals and non-positive row sums, then `1 - (1 / 2 : ℝ) • A` is a unit. -/
theorem isUnit_one_sub_half_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j ≤ 0) :
    IsUnit (1 - (1 / 2 : ℝ) • A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_nonneg : ∀ i, 0 ≤ w i :=
    nonneg_of_one_sub_half_smul_mulVec_nonneg hoff hsum fun i ↦ by rw [hw_ker]; exact le_rfl
  have hnegw_nonneg : ∀ i, 0 ≤ (-w) i :=
    nonneg_of_one_sub_half_smul_mulVec_nonneg hoff hsum fun i ↦ by
      rw [Matrix.mulVec_neg, hw_ker, neg_zero]; exact le_rfl
  refine hw_ne (funext fun i ↦ ?_)
  have h1 := hw_nonneg i
  have h2 := hnegw_nonneg i
  simp only [Pi.neg_apply] at h2
  rw [Pi.zero_apply]
  linarith

/-- Implicit half-step inverse positivity: if `A : Matrix (Fin n) (Fin n) ℝ` has non-negative
off-diagonals and non-positive row sums, then `(1 - (1 / 2 : ℝ) • A)⁻¹` is entrywise
non-negative. -/
theorem inv_one_sub_half_smul_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j ≤ 0) (i j : Fin n) :
    0 ≤ (1 - (1 / 2 : ℝ) • A)⁻¹ i j := by
  have hdet : IsUnit (1 - (1 / 2 : ℝ) • A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_half_smul hoff hsum)
  let w : Fin n → ℝ := (1 - (1 / 2 : ℝ) • A)⁻¹ *ᵥ Pi.single j 1
  have hw_eq : w i = (1 - (1 / 2 : ℝ) • A)⁻¹ i j := by
    dsimp only [w]
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hw_eq]
  refine nonneg_of_one_sub_half_smul_mulVec_nonneg hoff hsum (fun k ↦ ?_) i
  dsimp only [w]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, Pi.single_apply]
  split_ifs <;> norm_num

/-- The matrix Crank–Nicolson single-step propagator
`(1 - (1 / 2 : ℝ) • A)⁻¹ * (1 + (1 / 2 : ℝ) • A)` associated with spatial generator `A`. -/
noncomputable def crankNicolsonPropagator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - (1 / 2 : ℝ) • A)⁻¹ * (1 + (1 / 2 : ℝ) • A)

/-- Definitional unfolding of `crankNicolsonPropagator`. -/
theorem crankNicolsonPropagator_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    crankNicolsonPropagator A = (1 - (1 / 2 : ℝ) • A)⁻¹ * (1 + (1 / 2 : ℝ) • A) := by rfl

@[simp, grind =] lemma crankNicolsonPropagator_zero (n : ℕ) :
    crankNicolsonPropagator (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [crankNicolsonPropagator_def]

/-- Linear Crank–Nicolson step equation satisfied by `crankNicolsonPropagator A *ᵥ u`. -/
theorem one_sub_half_smul_mulVec_crankNicolsonPropagator {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j ≤ 0) (u : Fin n → ℝ) :
    (1 - (1 / 2 : ℝ) • A) *ᵥ (crankNicolsonPropagator A *ᵥ u) =
      (1 + (1 / 2 : ℝ) • A) *ᵥ u := by
  have hdet : IsUnit (1 - (1 / 2 : ℝ) • A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_half_smul hoff hsum)
  rw [crankNicolsonPropagator_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Exact Runge–Kutta stage equivalence connecting `crankNicolsonPropagator A *ᵥ u` to
`crankNicolsonTableau` on the linear vector field `v ↦ A *ᵥ v` at unit step. -/
theorem isStageSolution_crankNicolsonTableau_propagator {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j ≤ 0) (u : Fin n → ℝ) :
    let Y : Fin 2 → Fin n → ℝ := ![u, crankNicolsonPropagator A *ᵥ u]
    crankNicolsonTableau.IsStageSolution (fun v ↦ A *ᵥ v) 1 u Y ∧
      crankNicolsonTableau.stageOut (fun v ↦ A *ᵥ v) 1 u Y =
        crankNicolsonPropagator A *ᵥ u := by
  dsimp only
  have hstep := one_sub_half_smul_mulVec_crankNicolsonPropagator hoff hsum u
  have hY : crankNicolsonTableau.IsStageSolution (fun v ↦ A *ᵥ v) 1 u
      ![u, crankNicolsonPropagator A *ᵥ u] := by
    rw [isStageSolution_iff_forall]
    intro i
    fin_cases i
    · change u + (1 : ℝ) • ∑ j : Fin 2, crankNicolsonTableau.matrix 0 j •
          (A *ᵥ ![u, crankNicolsonPropagator A *ᵥ u] j) =
        ![u, crankNicolsonPropagator A *ᵥ u] 0
      simp
    · change u + (1 : ℝ) • ∑ j : Fin 2, crankNicolsonTableau.matrix 1 j •
          (A *ᵥ ![u, crankNicolsonPropagator A *ᵥ u] j) =
        ![u, crankNicolsonPropagator A *ᵥ u] 1
      ext k
      have hk := congr_fun hstep k
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [Fin.sum_univ_two, crankNicolsonTableau_matrix_one,
        crankNicolsonTableau_matrix_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith
  exact ⟨hY, stageOut_eq_last_of_isStageSolution
    crankNicolsonTableau_isStifflyAccurate hY⟩

/-- Entrywise non-negativity of `crankNicolsonPropagator A` under non-negative off-diagonals,
`-2 ≤ A i i`, and non-positive row sums. -/
theorem crankNicolsonPropagator_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hdiag : ∀ i, -2 ≤ A i i)
    (hsum : ∀ i, ∑ j, A i j ≤ 0) (i j : Fin n) :
    0 ≤ crankNicolsonPropagator A i j := by
  rw [crankNicolsonPropagator_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_one_sub_half_smul_nonneg hoff hsum i k)
      (one_add_half_smul_nonneg hoff hdiag k j)

/-- Entrywise order preservation (`u ≤ v → crankNicolsonPropagator A *ᵥ u ≤
crankNicolsonPropagator A *ᵥ v`) under non-negative off-diagonals, `-2 ≤ A i i`, and
non-positive row sums. -/
theorem crankNicolsonPropagator_mulVec_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hdiag : ∀ i, -2 ≤ A i i)
    (hsum : ∀ i, ∑ j, A i j ≤ 0) {u v : Fin n → ℝ} (huv : u ≤ v) :
    crankNicolsonPropagator A *ᵥ u ≤ crankNicolsonPropagator A *ᵥ v := by
  intro i
  have hdiff : (crankNicolsonPropagator A *ᵥ v) i - (crankNicolsonPropagator A *ᵥ u) i =
      ∑ j : Fin n, crankNicolsonPropagator A i j * (v j - u j) := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, Matrix.mulVec, dotProduct]
    rfl
  have hnonneg : 0 ≤ ∑ j : Fin n, crankNicolsonPropagator A i j * (v j - u j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (crankNicolsonPropagator_nonneg hoff hdiag hsum i j) (sub_nonneg.mpr (huv j))
  linarith

end MatrixPositivity

/-! ### 1D Tridiagonal Spatial Monotonicity Preservation -/

section TridiagonalMonotonicity

private def tridiagFluxMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i m ↦
    (if i = m.castSucc then A i m.succ else 0) +
      (if i = m.succ then -A i m.castSucc else 0)

private def tridiagDiffMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k m ↦ tridiagFluxMatrix A k.succ m - tridiagFluxMatrix A k.castSucc m

private lemma mulVec_eq_tridiagFluxMatrix_mulVec_diff {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (A *ᵥ v) i = (tridiagFluxMatrix A *ᵥ fun m : Fin n ↦ v m.succ - v m.castSucc) i := by
  have hsub : (A *ᵥ v) i = ∑ j : Fin (n + 1), A i j * (v j - v i) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum i, zero_mul, sub_zero]
  have hsplit_term : ∀ j : Fin (n + 1),
      A i j * (v j - v i) =
        (if (j : ℕ) = (i : ℕ) + 1 then A i j * (v j - v i) else 0) +
          (if (i : ℕ) = (j : ℕ) + 1 then A i j * (v j - v i) else 0) := fun j ↦ by
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      · by_cases h0 : j = i
        · subst h0; simp
        · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h0
          have hfar : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, htri i j hfar, zero_mul, add_zero]
  rw [hsub, Finset.sum_congr rfl fun j _ ↦ hsplit_term j, Finset.sum_add_distrib]
  have hright :
      (∑ j : Fin (n + 1), if (j : ℕ) = (i : ℕ) + 1 then A i j * (v j - v i) else 0) =
        ∑ m : Fin n,
          (if i = m.castSucc then A i m.succ else 0) * (v m.succ - v m.castSucc) := by
    rw [Fin.sum_univ_succ]
    have h0 : ¬ ((0 : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by simp
    simp only [h0, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : i = m.castSucc
    · have hm_val : ((m.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by
        rw [hm, Fin.val_succ, Fin.val_castSucc]
      rw [ite_eq_left hm_val, ite_eq_left hm, hm]
    · have hm_val : ¬ ((m.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_succ]
        intro heq
        exact hm (Fin.ext (by rw [Fin.val_castSucc]; omega))
      rw [ite_eq_right hm_val, ite_eq_right hm, zero_mul]
  have hleft :
      (∑ j : Fin (n + 1), if (i : ℕ) = (j : ℕ) + 1 then A i j * (v j - v i) else 0) =
        ∑ m : Fin n,
          (if i = m.succ then -A i m.castSucc else 0) * (v m.succ - v m.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (i : ℕ) = ((Fin.last n : Fin (n + 1)) : ℕ) + 1 := by
      rw [Fin.val_last]
      exact ne_of_lt i.isLt
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : i = m.succ
    · have hm_val : (i : ℕ) = ((m.castSucc : Fin (n + 1)) : ℕ) + 1 := by
        rw [hm, Fin.val_succ, Fin.val_castSucc]
      rw [ite_eq_left hm_val, ite_eq_left hm, hm]
      ring
    · have hm_val : ¬ (i : ℕ) = ((m.castSucc : Fin (n + 1)) : ℕ) + 1 := by
        rw [Fin.val_castSucc]
        intro heq
        exact hm (Fin.ext heq)
      rw [ite_eq_right hm_val, ite_eq_right hm, zero_mul]
  rw [hright, hleft, ← Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct, tridiagFluxMatrix, Matrix.of_apply, add_mul]

private lemma diff_mulVec_eq_tridiagDiffMatrix_mulVec {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0) (v : Fin (n + 1) → ℝ) :
    (fun k : Fin n ↦ (A *ᵥ v) k.succ - (A *ᵥ v) k.castSucc) =
      tridiagDiffMatrix A *ᵥ fun m : Fin n ↦ v m.succ - v m.castSucc := by
  ext k
  rw [mulVec_eq_tridiagFluxMatrix_mulVec_diff htri hsum v k.succ,
    mulVec_eq_tridiagFluxMatrix_mulVec_diff htri hsum v k.castSucc]
  simp only [Matrix.mulVec, dotProduct, tridiagDiffMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]

private lemma tridiagDiffMatrix_offDiag_nonneg {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j) {k m : Fin n} (hkm : k ≠ m) :
    0 ≤ tridiagDiffMatrix A k m := by
  have hk_succ_ne : k.succ ≠ m.succ := fun h ↦ hkm (Fin.succ_injective _ h)
  have hk_cast_ne : k.castSucc ≠ m.castSucc := fun h ↦ hkm (Fin.castSucc_injective _ h)
  dsimp only [tridiagDiffMatrix, tridiagFluxMatrix]
  simp only [Matrix.of_apply, hk_succ_ne, hk_cast_ne, ↓reduceIte, add_zero, zero_add]
  have h1 : 0 ≤ if k.succ = m.castSucc then A k.succ m.succ else 0 := by
    split_ifs
    · exact hoff k.succ m.succ hk_succ_ne
    · exact le_rfl
  have h2 : (if k.castSucc = m.succ then -A k.castSucc m.castSucc else 0) ≤ 0 := by
    split_ifs
    · linarith [hoff k.castSucc m.castSucc hk_cast_ne]
    · exact le_rfl
  linarith

private lemma tridiagDiffMatrix_diag {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (m : Fin n) :
    tridiagDiffMatrix A m m = -(A m.castSucc m.succ + A m.succ m.castSucc) := by
  have hne1 : m.succ ≠ m.castSucc := Fin.ne_of_gt m.castSucc_lt_succ
  have hne2 : m.castSucc ≠ m.succ := hne1.symm
  dsimp only [tridiagDiffMatrix, tridiagFluxMatrix]
  simp only [Matrix.of_apply, hne1, hne2, ↓reduceIte, zero_add, add_zero]
  ring

private lemma tridiagDiffMatrix_col_sum_nonpos {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j) (m : Fin n) :
    ∑ k : Fin n, tridiagDiffMatrix A k m ≤ 0 := by
  have htele :
      (∑ k : Fin n, tridiagDiffMatrix A k m) =
        tridiagFluxMatrix A (Fin.last n) m - tridiagFluxMatrix A 0 m := by
    dsimp only [tridiagDiffMatrix]
    simp only [Matrix.of_apply]
    have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ tridiagFluxMatrix A i m)
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ tridiagFluxMatrix A i m)
    rw [Finset.sum_sub_distrib]
    linarith
  rw [htele]
  have hlast_nonpos : tridiagFluxMatrix A (Fin.last n) m ≤ 0 := by
    have hne : Fin.last n ≠ m.castSucc := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      exact Nat.ne_of_lt m.isLt hv.symm
    dsimp only [tridiagFluxMatrix]
    simp only [Matrix.of_apply, hne, ↓reduceIte, zero_add]
    split_ifs with hl
    · linarith [hoff (Fin.last n) m.castSucc hne]
    · exact le_rfl
  have h0_nonneg : 0 ≤ tridiagFluxMatrix A 0 m := by
    have hne : (0 : Fin (n + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
    dsimp only [tridiagFluxMatrix]
    simp only [Matrix.of_apply, hne, ↓reduceIte, add_zero]
    split_ifs with h0
    · exact hoff 0 m.succ hne
    · exact le_rfl
  linarith

/-- **Unconditional spatial monotonicity preservation for the implicit half-step**: for every
tridiagonal zero-row-sum matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with non-negative
off-diagonal entries, `(1 - (1 / 2 : ℝ) • A)⁻¹` preserves `Monotone` vectors without any
time-step restriction. -/
theorem monotone_inv_one_sub_half_smul_mulVec {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    {y : Fin (n + 1) → ℝ} (hy : Monotone y) :
    Monotone ((1 - (1 / 2 : ℝ) • A)⁻¹ *ᵥ y) := by
  let w : Fin (n + 1) → ℝ := (1 - (1 / 2 : ℝ) • A)⁻¹ *ᵥ y
  have hsum_le : ∀ i, ∑ j, A i j ≤ 0 := fun i ↦ (hsum i).le
  have hdetA : IsUnit (1 - (1 / 2 : ℝ) • A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_half_smul hoff hsum_le)
  have hMw : (1 - (1 / 2 : ℝ) • A) *ᵥ w = y := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
  let B : Matrix (Fin n) (Fin n) ℝ := (tridiagDiffMatrix A)ᵀ
  have hB_off : ∀ k m : Fin n, k ≠ m → 0 ≤ B k m :=
    fun k m hkm ↦ tridiagDiffMatrix_offDiag_nonneg hoff hkm.symm
  have hB_sum : ∀ m : Fin n, ∑ k : Fin n, B m k ≤ 0 :=
    fun m ↦ tridiagDiffMatrix_col_sum_nonpos hoff m
  have hinter := diff_mulVec_eq_tridiagDiffMatrix_mulVec htri hsum w
  have hdiff_eq :
      ((1 - (1 / 2 : ℝ) • tridiagDiffMatrix A) *ᵥ fun m : Fin n ↦ w m.succ - w m.castSucc) =
        fun k : Fin n ↦ y k.succ - y k.castSucc := by
    ext k
    have hk : ((1 - (1 / 2 : ℝ) • A) *ᵥ w) k.succ - ((1 - (1 / 2 : ℝ) • A) *ᵥ w) k.castSucc =
        y k.succ - y k.castSucc := by rw [hMw]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hk ⊢
    have hAw := congr_fun hinter k
    linarith
  have hunit_BT : IsUnit (1 - (1 / 2 : ℝ) • B) := isUnit_one_sub_half_smul hB_off hB_sum
  have htrans_eq : (1 - (1 / 2 : ℝ) • tridiagDiffMatrix A)ᵀ = 1 - (1 / 2 : ℝ) • B := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  have hdet_D : IsUnit (1 - (1 / 2 : ℝ) • tridiagDiffMatrix A).det := by
    rw [← Matrix.det_transpose, htrans_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit_BT
  have hinv_D_nonneg : ∀ k m : Fin n, 0 ≤ (1 - (1 / 2 : ℝ) • tridiagDiffMatrix A)⁻¹ k m := by
    intro k m
    have hinv_T :
        ((1 - (1 / 2 : ℝ) • tridiagDiffMatrix A)⁻¹)ᵀ = (1 - (1 / 2 : ℝ) • B)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, htrans_eq]
    have hmk := inv_one_sub_half_smul_nonneg hB_off hB_sum m k
    rwa [← hinv_T, Matrix.transpose_apply] at hmk
  rw [Fin.monotone_iff_le_succ]
  intro k
  have hsolve :
      (fun m : Fin n ↦ w m.succ - w m.castSucc) =
        (1 - (1 / 2 : ℝ) • tridiagDiffMatrix A)⁻¹ *ᵥ
          fun m : Fin n ↦ y m.succ - y m.castSucc := by
    rw [← hdiff_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_D, Matrix.one_mulVec]
  have hk := congr_fun hsolve k
  have hnonneg :
      0 ≤ ((1 - (1 / 2 : ℝ) • tridiagDiffMatrix A)⁻¹ *ᵥ
        fun m : Fin n ↦ y m.succ - y m.castSucc) k := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hinv_D_nonneg k m) (sub_nonneg.mpr (hy m.castSucc_le_succ))
  change w k.castSucc ≤ w k.succ
  linarith

/-- **Explicit half-step spatial monotonicity preservation**: on a tridiagonal zero-row-sum matrix
`A` with non-negative off-diagonals and adjacent off-diagonal sum `A_{k, k+1} + A_{k+1, k} ≤ 2`,
`1 + (1 / 2 : ℝ) • A` preserves `Monotone` vectors. -/
theorem monotone_one_add_half_smul_mulVec {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    (hadj : ∀ k : Fin n, A k.castSucc k.succ + A k.succ k.castSucc ≤ 2)
    {u : Fin (n + 1) → ℝ} (hu : Monotone u) :
    Monotone ((1 + (1 / 2 : ℝ) • A) *ᵥ u) := by
  have hD_nonneg : ∀ k m : Fin n, 0 ≤ (1 + (1 / 2 : ℝ) • tridiagDiffMatrix A) k m :=
    one_add_half_smul_nonneg (fun k m hkm ↦ tridiagDiffMatrix_offDiag_nonneg hoff hkm) fun m ↦ by
      rw [tridiagDiffMatrix_diag]
      linarith [hadj m]
  have hinter := diff_mulVec_eq_tridiagDiffMatrix_mulVec htri hsum u
  rw [Fin.monotone_iff_le_succ]
  intro k
  have hdiff :
      ((1 + (1 / 2 : ℝ) • A) *ᵥ u) k.succ - ((1 + (1 / 2 : ℝ) • A) *ᵥ u) k.castSucc =
        ((1 + (1 / 2 : ℝ) • tridiagDiffMatrix A) *ᵥ
          fun m : Fin n ↦ u m.succ - u m.castSucc) k := by
    have hAu := congr_fun hinter k
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hAu ⊢
    linarith
  have hnonneg :
      0 ≤ ((1 + (1 / 2 : ℝ) • tridiagDiffMatrix A) *ᵥ
        fun m : Fin n ↦ u m.succ - u m.castSucc) k := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hD_nonneg k m) (sub_nonneg.mpr (hu m.castSucc_le_succ))
  linarith

/-- **Crank–Nicolson spatial monotonicity preservation (adjacent off-diagonal criterion)**:
for any tridiagonal zero-row-sum matrix `A` with non-negative off-diagonals and
`A_{k, k+1} + A_{k+1, k} ≤ 2`, `crankNicolsonPropagator A` preserves `Monotone` vectors. -/
theorem monotone_crankNicolsonPropagator_mulVec_of_adj_le_two {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    (hadj : ∀ k : Fin n, A k.castSucc k.succ + A k.succ k.castSucc ≤ 2)
    {u : Fin (n + 1) → ℝ} (hu : Monotone u) :
    Monotone (crankNicolsonPropagator A *ᵥ u) := by
  rw [crankNicolsonPropagator_def, ← Matrix.mulVec_mulVec]
  exact monotone_inv_one_sub_half_smul_mulVec htri hoff hsum
    (monotone_one_add_half_smul_mulVec htri hoff hsum hadj hu)

/-- **Crank–Nicolson spatial monotonicity preservation under `-1 ≤ A i i`**:
for any tridiagonal zero-row-sum generator `A` with non-negative off-diagonals and diagonal
entries satisfying `-1 ≤ A i i`, `crankNicolsonPropagator A` preserves `Monotone` vectors. -/
theorem monotone_crankNicolsonPropagator_mulVec_of_diag_ge_neg_one {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    (hdiag : ∀ i : Fin (n + 1), -1 ≤ A i i)
    {u : Fin (n + 1) → ℝ} (hu : Monotone u) :
    Monotone (crankNicolsonPropagator A *ᵥ u) := by
  refine monotone_crankNicolsonPropagator_mulVec_of_adj_le_two htri hoff hsum (fun k ↦ ?_) hu
  have hentry_le_one : ∀ i j : Fin (n + 1), i ≠ j → A i j ≤ 1 := fun i j hij ↦ by
    have hpair : A i i + A i j ≤ ∑ l : Fin (n + 1), A i l := by
      have hsub : ({i, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ hl_not ↦
        hoff i l fun hli ↦ hl_not (by simp [hli.symm])
    linarith [hsum i, hdiag i]
  have h1 : A k.castSucc k.succ ≤ 1 :=
    hentry_le_one k.castSucc k.succ (Fin.ne_of_lt k.castSucc_lt_succ)
  have h2 : A k.succ k.castSucc ≤ 1 :=
    hentry_le_one k.succ k.castSucc (Fin.ne_of_gt k.castSucc_lt_succ)
  linarith

/-- **On-grid Crank–Nicolson spatial monotonicity preservation for 1D diffusion (`r = q = 0`)**:
for any tridiagonal zero-row-sum diffusion matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with
non-negative off-diagonals, `-2 ≤ A i i`, absorbing boundary rows `A 0 = 0` and
`A (Fin.last n) = 0`, and centered interior symmetry `A_{i, i-1} = A_{i, i+1}`,
`crankNicolsonPropagator A` preserves `Monotone` spatial profiles. -/
theorem monotone_crankNicolsonPropagator_mulVec_diffusion {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hdiag : ∀ i : Fin (n + 1), -2 ≤ A i i)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    (h0 : A 0 = 0) (hn : A (Fin.last n) = 0)
    (hsym : ∀ k₁ k₂ : Fin n, k₁.succ = k₂.castSucc →
      A k₁.succ k₁.castSucc = A k₂.castSucc k₂.succ)
    {u : Fin (n + 1) → ℝ} (hu : Monotone u) :
    Monotone (crankNicolsonPropagator A *ᵥ u) := by
  refine monotone_crankNicolsonPropagator_mulVec_of_adj_le_two htri hoff hsum (fun k ↦ ?_) hu
  have htriple_le : ∀ (i j₁ j₂ : Fin (n + 1)), j₁ ≠ i → i ≠ j₂ → j₁ ≠ j₂ →
      A i j₁ + A i i + A i j₂ ≤ 0 := fun i j₁ j₂ h1 h2 h3 ↦ by
    have hmem_sub : ({j₁, i, j₂} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : ∑ l ∈ ({j₁, i, j₂} : Finset (Fin (n + 1))), A i l =
        A i j₁ + A i i + A i j₂ := by
      have hj₁_not : j₁ ∉ ({i, j₂} : Finset (Fin (n + 1))) := by simp [h1, h3]
      rw [Finset.sum_insert hj₁_not, Finset.sum_pair h2, add_assoc]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hmem_sub fun l _ hl_not ↦
      hoff i l fun hli ↦ hl_not (by simp [hli.symm])
    linarith [hsum i]
  have hright_le_one : A k.castSucc k.succ ≤ 1 := by
    by_cases hk0 : (k : ℕ) = 0
    · have hk_eq : k.castSucc = 0 := Fin.ext hk0
      rw [hk_eq, h0, Pi.zero_apply]
      norm_num
    · let k₁ : Fin n := ⟨(k : ℕ) - 1, by omega⟩
      have hk₁_succ : k₁.succ = k.castSucc := Fin.ext (by simp [k₁]; omega)
      have heq := hsym k₁ k hk₁_succ
      rw [hk₁_succ] at heq
      have hlt₁ : k₁.castSucc < k.castSucc := by
        rw [← hk₁_succ]
        exact k₁.castSucc_lt_succ
      have h1 : k₁.castSucc ≠ k.castSucc := Fin.ne_of_lt hlt₁
      have h2 : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
      have h3 : k₁.castSucc ≠ k.succ := Fin.ne_of_lt (hlt₁.trans k.castSucc_lt_succ)
      have htr := htriple_le k.castSucc k₁.castSucc k.succ h1 h2 h3
      linarith [hdiag k.castSucc]
  have hleft_le_one : A k.succ k.castSucc ≤ 1 := by
    by_cases hkn : (k : ℕ) + 1 = n
    · have hk_eq : k.succ = Fin.last n := Fin.ext (by simp [hkn])
      rw [hk_eq, hn, Pi.zero_apply]
      norm_num
    · have hlt : (k : ℕ) + 1 < n := by omega
      let k₂ : Fin n := ⟨(k : ℕ) + 1, hlt⟩
      have hk₂_cast : k.succ = k₂.castSucc := Fin.ext (by simp [k₂])
      have heq := hsym k k₂ hk₂_cast
      rw [← hk₂_cast] at heq
      have hlt₂ : k.succ < k₂.succ := by
        rw [hk₂_cast]
        exact k₂.castSucc_lt_succ
      have h1 : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
      have h2 : k.succ ≠ k₂.succ := Fin.ne_of_lt hlt₂
      have h3 : k.castSucc ≠ k₂.succ := Fin.ne_of_lt (k.castSucc_lt_succ.trans hlt₂)
      have htr := htriple_le k.succ k.castSucc k₂.succ h1 h2 h3
      linarith [hdiag k.succ]
  linarith

/-- **Multi-step Crank–Nicolson spatial monotonicity preservation**: under the hypotheses of
`monotone_crankNicolsonPropagator_mulVec_diffusion`, every iterate `m : ℕ` of the Crank–Nicolson
propagator preserves `Monotone` profiles (in particular on one-touch step payoffs at `m = 400`). -/
theorem monotone_iterate_crankNicolsonPropagator_mulVec_diffusion {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (htri : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0)
    (hoff : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ A i j)
    (hdiag : ∀ i : Fin (n + 1), -2 ≤ A i i)
    (hsum : ∀ i : Fin (n + 1), ∑ j, A i j = 0)
    (h0 : A 0 = 0) (hn : A (Fin.last n) = 0)
    (hsym : ∀ k₁ k₂ : Fin n, k₁.succ = k₂.castSucc →
      A k₁.succ k₁.castSucc = A k₂.castSucc k₂.succ)
    {u : Fin (n + 1) → ℝ} (hu : Monotone u) (m : ℕ) :
    Monotone ((fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact monotone_crankNicolsonPropagator_mulVec_diffusion htri hoff hdiag hsum h0 hn hsym ih

/-- Constant vectors are exact fixed points of `crankNicolsonPropagator A` for any zero-row-sum
spatial generator `A` with non-negative off-diagonal entries. -/
theorem crankNicolsonPropagator_mulVec_const {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hsum : ∀ i, ∑ j, A i j = 0) (c : ℝ) :
    crankNicolsonPropagator A *ᵥ Function.const (Fin n) c = Function.const (Fin n) c := by
  have hdet : IsUnit (1 - (1 / 2 : ℝ) • A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_half_smul hoff fun i ↦ (hsum i).le)
  have hAc : A *ᵥ Function.const (Fin n) c = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hsum i]
  have hplus : (1 + (1 / 2 : ℝ) • A) *ᵥ Function.const (Fin n) c = Function.const (Fin n) c := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAc, smul_zero, add_zero]
  have hminus : (1 - (1 / 2 : ℝ) • A) *ᵥ Function.const (Fin n) c = Function.const (Fin n) c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAc, smul_zero, sub_zero]
  rw [crankNicolsonPropagator_def, ← Matrix.mulVec_mulVec, hplus]
  nth_rw 1 [← hminus]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Intended-domain consistency witness on a spatially varying 4-node diffusion grid (`S_0 = 0` to
`S_3 = L^+`) with unit one-touch step payoff `u = ![0, 0, 0, 1]`: all hypotheses of
`monotone_iterate_crankNicolsonPropagator_mulVec_diffusion` hold simultaneously with strictly
negative distinct interior diagonals (`A 1 1 = -1`, `A 2 2 = -2`), and every Crank–Nicolson
iterate remains `Monotone` and bounded in `[0, 1]`. -/
theorem exists_diffusion_oneTouch_monotone_iterate :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ),
      A 1 1 = -1 ∧ A 2 2 = -2 ∧ u 0 = 0 ∧ u 3 = 1 ∧
        (∀ m : ℕ, Monotone ((fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u)) ∧
        (∀ m : ℕ, ∀ i : Fin 4,
          0 ≤ ((fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u) i ∧
            ((fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u) i ≤ 1) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2 | 1, 1 => -1 | 1, 2 => 1 / 2
    | 2, 1 => 1     | 2, 2 => -2 | 2, 3 => 1
    | _, _ => 0
  let u : Fin 4 → ℝ := ![0, 0, 0, 1]
  have htri : ∀ i j : Fin 4, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → A i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  have hoff : ∀ i j : Fin 4, i ≠ j → 0 ≤ A i j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  have hdiag : ∀ i : Fin 4, -2 ≤ A i i := by
    intro i; fin_cases i <;> norm_num [A]
  have hsum : ∀ i : Fin 4, ∑ j, A i j = 0 := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_four, A] <;> norm_num
  have h0 : A 0 = 0 := by ext j; fin_cases j <;> rfl
  have hn : A (Fin.last 3) = 0 := by ext j; fin_cases j <;> rfl
  have hsym : ∀ k₁ k₂ : Fin 3, k₁.succ = k₂.castSucc →
      A k₁.succ k₁.castSucc = A k₂.castSucc k₂.succ := by
    intro k₁ k₂ hk; fin_cases k₁ <;> fin_cases k₂ <;> simp_all [A]
  have hu : Monotone u := by
    rw [Fin.monotone_iff_le_succ]
    intro k; fin_cases k <;> simp [u]
  refine ⟨A, u, rfl, rfl, rfl, rfl,
    monotone_iterate_crankNicolsonPropagator_mulVec_diffusion htri hoff hdiag hsum h0 hn hsym hu,
    fun m ↦ ?_⟩
  induction m with
  | zero => intro i; fin_cases i <;> simp [u]
  | succ m ih =>
    intro i
    rw [Function.iterate_succ_apply']
    have hlo : (0 : Fin 4 → ℝ) ≤ (fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u :=
      fun j ↦ (ih j).1
    have hhi : (fun v ↦ crankNicolsonPropagator A *ᵥ v)^[m] u ≤ Function.const (Fin 4) 1 :=
      fun j ↦ (ih j).2
    have hstep_lo := crankNicolsonPropagator_mulVec_mono hoff hdiag (fun j ↦ (hsum j).le) hlo i
    have hstep_hi := crankNicolsonPropagator_mulVec_mono hoff hdiag (fun j ↦ (hsum j).le) hhi i
    rw [Matrix.mulVec_zero, Pi.zero_apply] at hstep_lo
    rw [crankNicolsonPropagator_mulVec_const hoff hsum 1] at hstep_hi
    exact ⟨hstep_lo, hstep_hi⟩

end TridiagonalMonotonicity

end Papers.arxiv_2308_04629
