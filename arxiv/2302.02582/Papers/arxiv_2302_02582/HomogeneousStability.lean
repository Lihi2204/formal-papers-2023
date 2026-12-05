module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2302_02582.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Steady-State Stability and Stationary 4D Continuation (§3.2 & §4)

This module formalizes the linear stability analysis of spatially homogeneous steady states under
homogeneous Neumann boundary conditions (§3.2, Theorem 4, `main.tex` lines 442–501) and the
four-dimensional spatial first-order continuation system, linearization matrix `B`, fourfold
eigenvalue symmetry, and double-root Turing / Belyakov–Devaney criterion (§4, `main.tex`
lines 680–716) for `arXiv:2302.02582v1`.

It also establishes explicit rational counterexamples documenting three mathematical discrepancies
in the source statements:
1. In Theorem 4(b), under `1 < γ` and `transcriticalThreshold α γ η < σ` alone (without
   `α + 1 < γ`), `E₁ = (u₁, 0)` can be Hurwitz stable across every Neumann mode `j ≥ 0`
   (`modalLinearMatrix_axialRoot₁_stable_counterexample`).
2. In Theorem 4(c), without the condition `1 / 2 < u_*`, `σ > spatialStabilityThreshold γ u_* v_*`
   does not prevent Turing instability on positive modes
   (`modalLinearMatrix_coexistence_turing_counterexample_below_half`).
3. Between equations `(10)` and `(11)`, omitting the factor `u_*` in the `(0, 0)` entry of `J(E_*)`
   shifts `hopfThresholdExpr` above the exact mode-`0` trace threshold of `modalLinearMatrix`
   (`modalLinearMatrix_coexistence_hopfThresholdExpr_gap_counterexample`).

## Main declarations

* §3.2 Wavenumbers & modal invariants: `neumannEigenvalue_zero`, `neumannEigenvalue_nonneg`,
  `neumannEigenvalue_pos`, `modalLinearMatrix_zero`, `modalLinearMatrix_trace`,
  `modalLinearMatrix_det`.
* §3.2 Theorem 4(a) (`E₀`): `equilibriumJacobian_trivial_eq`, `modalLinearMatrix_trivial_trace`,
  `modalLinearMatrix_trivial_det`, `modalLinearMatrix_trivial_isHurwitzStable`.
* §3.2 Theorem 4(b) (`E₂` and `E₁`): `equilibriumJacobian_axial_eq`,
  `modalLinearMatrix_axialRoot₂_pos_eigenvalue`,
  `modalLinearMatrix_axialRoot₂_not_isHurwitzStable`,
  `modalLinearMatrix_axialRoot₁_det_neg_of_lt`,
  `modalLinearMatrix_axialRoot₁_not_isHurwitzStable_of_lt`,
  `axialRoot₁_gt_predatorThreshold_of_transcritical`,
  `modalLinearMatrix_axialRoot₁_not_isHurwitzStable_of_transcritical`,
  `modalLinearMatrix_axialRoot₁_stable_counterexample`.
* §3.2 Theorem 4(c) (`E_*`): `interiorEquilibrium_identities`,
  `equilibriumJacobian_coexistence_relation`,
  `coexistence_signs_and_det_pos_of_gt_spatialThreshold`,
  `coexistenceJacobian_isHurwitzStable_of_gt_spatialThreshold`,
  `modalLinearMatrix_coexistence_isHurwitzStable`,
  `coexistenceTrace_pos_of_lt_hopfThresholdExpr`,
  `coexistenceJacobian_not_isHurwitzStable_of_lt_hopfThresholdExpr`,
  `modalLinearMatrix_coexistence_zero_trace_pos_iff`,
  `modalLinearMatrix_coexistence_zero_not_isHurwitzStable`,
  `modalLinearMatrix_coexistence_hopfThresholdExpr_gap_counterexample`,
  `modalLinearMatrix_coexistence_turing_counterexample_below_half`.
* §4 Stationary 4D continuation & matrix `B`: `isNeumannSteadyState_iff_fourDimFirstOrder`,
  `stationaryLinearMatrixB_charpoly`, `stationaryLinearMatrixB_eval_charpoly_complex`,
  `stationaryLinearMatrixB_eval_charpoly_real`,
  `stationaryLinearMatrixB_charpoly_fourfold_symmetry`,
  `stationaryDispersionPoly_double_root_iff`,
  `stationaryLinearMatrixB_charpoly_at_double_root`,
  `stationaryLinearMatrixB_turing_double_imaginary_roots`,
  `stationaryLinearMatrixB_bd_double_real_roots`,
  `stationaryLinearMatrixB_mode_branchPoint_iff`,
  `modalLinearMatrix_zero_beta_isHurwitzStable`.
-/

public section

open Filter Matrix Polynomial Set Topology

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Private Quadratic Root and Continuity Helpers -/

private lemma axialDisc_pos {σ η : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) :
    0 < σ ∧ 0 < σ ^ 2 - 4 * σ * η ∧ Real.sqrt (σ ^ 2 - 4 * σ * η) < σ := by
  have hσ_pos : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  refine ⟨hσ_pos, hdisc, ?_⟩
  calc Real.sqrt (σ ^ 2 - 4 * σ * η)
      < Real.sqrt (σ ^ 2) := Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
    _ = σ := Real.sqrt_sq hσ_pos.le

private lemma axialRoots_bounds_and_poly {σ η : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) :
    0 < axialRoot₂ σ η ∧ axialRoot₂ σ η < 1 / 2 ∧
      1 / 2 < axialRoot₁ σ η ∧ axialRoot₁ σ η < 1 ∧
      axialPoly σ η (axialRoot₁ σ η) = 0 ∧
      axialPoly σ η (axialRoot₂ σ η) = 0 ∧
      ∀ u : ℝ, axialPoly σ η u = -σ * (u - axialRoot₁ σ η) * (u - axialRoot₂ σ η) := by
  obtain ⟨hσ_pos, hdisc, hsqrt_lt⟩ := axialDisc_pos hη hσ
  set s := Real.sqrt (σ ^ 2 - 4 * σ * η) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hsq : s ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt hdisc.le
  have h2σ : (0 : ℝ) < 2 * σ := by linarith
  have hu2_pos : 0 < axialRoot₂ σ η := by
    rw [axialRoot₂_def, ← hs_def]; exact div_pos (by linarith) h2σ
  have hu2_half : axialRoot₂ σ η < 1 / 2 := by
    rw [axialRoot₂_def, ← hs_def, div_lt_div_iff₀ h2σ two_pos]; linarith
  have hu1_half : 1 / 2 < axialRoot₁ σ η := by
    rw [axialRoot₁_def, ← hs_def, div_lt_div_iff₀ two_pos h2σ]; linarith
  have hu1_one : axialRoot₁ σ η < 1 := by
    rw [axialRoot₁_def, ← hs_def, div_lt_one h2σ]; linarith
  have hfac : ∀ u : ℝ, axialPoly σ η u = -σ * (u - axialRoot₁ σ η) * (u - axialRoot₂ σ η) := by
    intro u
    rw [axialPoly_apply, axialRoot₁_def, axialRoot₂_def, ← hs_def]
    have hprod : -σ * (u - (σ + s) / (2 * σ)) * (u - (σ - s) / (2 * σ)) =
        σ * u * (1 - u) - (σ ^ 2 - s ^ 2) / (4 * σ) := by
      field_simp [hσ_pos.ne']; ring
    rw [hprod, hsq]
    field_simp [hσ_pos.ne']; ring
  exact ⟨hu2_pos, hu2_half, hu1_half, hu1_one, by rw [hfac]; ring, by rw [hfac]; ring, hfac⟩

private lemma eqOn_Icc_of_continuousOn_of_eqOn_Ioo {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (heq : ∀ x ∈ Ioo 0 L, f x = g x) :
    ∀ x ∈ Icc 0 L, f x = g x := by
  intro x hx
  have hcl : x ∈ closure (Ioo 0 L) := by rw [closure_Ioo hL.ne]; exact hx
  have : NeBot (𝓝[Ioo 0 L] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf_lim : Tendsto f (𝓝[Ioo 0 L] x) (𝓝 (f x)) := (hf x hx).mono Ioo_subset_Icc_self
  have hg_lim : Tendsto g (𝓝[Ioo 0 L] x) (𝓝 (g x)) := (hg x hx).mono Ioo_subset_Icc_self
  have hev : f =ᶠ[𝓝[Ioo 0 L] x] g :=
    Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦ heq y hy
  exact tendsto_nhds_unique (hf_lim.congr' hev) hg_lim

/-! ### 2. §3.2 Neumann Wavenumbers and Modal Linearization Invariants -/

/-- The homogeneous (`j = 0`) Neumann Laplacian eigenvalue `k₀` vanishes. -/
theorem neumannEigenvalue_zero (L : ℝ) : neumannEigenvalue L 0 = 0 := by
  simp [neumannEigenvalue_apply]

/-- Every Neumann Laplacian eigenvalue `k_j = (j π / L)²` is nonnegative. -/
theorem neumannEigenvalue_nonneg (L : ℝ) (j : ℕ) : 0 ≤ neumannEigenvalue L j := by
  rw [neumannEigenvalue_apply]; exact sq_nonneg _

/-- For `0 < L` and `j ≠ 0`, the `j`-th Neumann Laplacian eigenvalue `k_j` is strictly positive. -/
theorem neumannEigenvalue_pos {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : j ≠ 0) :
    0 < neumannEigenvalue L j := by
  rw [neumannEigenvalue_apply]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  exact sq_pos_of_pos (div_pos (mul_pos hj_pos Real.pi_pos) hL)

/-- On the homogeneous (`j = 0`) mode, `modalLinearMatrix` reduces to `equilibriumJacobian`. -/
@[simp]
theorem modalLinearMatrix_zero (σ η α β γ d L u v : ℝ) :
    modalLinearMatrix σ η α β γ d L u v 0 = equilibriumJacobian σ η α β γ u v := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [modalLinearMatrix_def]

/-- Trace formula `tr(ℒ_j) = tr(J(E)) - (1 + d) k_j` (`main.tex`, line 475). -/
theorem modalLinearMatrix_trace (σ η α β γ d L u v : ℝ) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L u v j).trace =
      (equilibriumJacobian σ η α β γ u v).trace - (1 + d) * neumannEigenvalue L j := by
  rw [modalLinearMatrix_def, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Determinant formula `det(ℒ_j) = d k_j² - (d J₀₀ + J₁₁) k_j + det(J(E))`
(`main.tex`, line 475). -/
theorem modalLinearMatrix_det (σ η α β γ d L u v : ℝ) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L u v j).det =
      d * neumannEigenvalue L j ^ 2 -
        (d * equilibriumJacobian σ η α β γ u v 0 0 +
          equilibriumJacobian σ η α β γ u v 1 1) * neumannEigenvalue L j +
        (equilibriumJacobian σ η α β γ u v).det := by
  rw [modalLinearMatrix_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma modal_hurwitz_of_neg_diag_pos_det {σ η α β γ d L u v : ℝ} (hd : 0 < d)
    (h00 : equilibriumJacobian σ η α β γ u v 0 0 < 0)
    (h11 : equilibriumJacobian σ η α β γ u v 1 1 < 0)
    (hdet : 0 < (equilibriumJacobian σ η α β γ u v).det) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L u v j).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, modalLinearMatrix_trace, modalLinearMatrix_det]
  have htr : (equilibriumJacobian σ η α β γ u v).trace < 0 := by
    rw [Matrix.trace_fin_two]; linarith
  have hk : 0 ≤ neumannEigenvalue L j := neumannEigenvalue_nonneg L j
  have hk_tr : 0 ≤ (1 + d) * neumannEigenvalue L j := mul_nonneg (by linarith) hk
  have hk_sq : 0 ≤ d * neumannEigenvalue L j ^ 2 := by positivity
  have hk_lin : (d * equilibriumJacobian σ η α β γ u v 0 0 +
      equilibriumJacobian σ η α β γ u v 1 1) * neumannEigenvalue L j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hk
  exact ⟨by linarith, by linarith⟩

/-! ### 3. §3.2 Theorem 4(a): Asymptotic Stability of the Trivial Equilibrium `E₀` -/

/-- At `E₀ = (0, 0)`, `equilibriumJacobian` evaluates to `diag(-η, -1)` (`main.tex`, line 477). -/
theorem equilibriumJacobian_trivial_eq (σ η α β γ : ℝ) :
    equilibriumJacobian σ η α β γ 0 0 = !![-η, 0; 0, -1] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [equilibriumJacobian_def]

/-- Modal trace at `E₀ = (0, 0)`: `tr(ℒ_j) = -(η + 1 + (1 + d) k_j)` (`main.tex`, line 480). -/
theorem modalLinearMatrix_trivial_trace (σ η α β γ d L : ℝ) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L 0 0 j).trace =
      -(η + 1 + (1 + d) * neumannEigenvalue L j) := by
  rw [modalLinearMatrix_trace, equilibriumJacobian_trivial_eq, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Modal determinant at `E₀ = (0, 0)`: `det(ℒ_j) = d k_j² + (d η + 1) k_j + η`
(`main.tex`, line 480). -/
theorem modalLinearMatrix_trivial_det (σ η α β γ d L : ℝ) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L 0 0 j).det =
      d * neumannEigenvalue L j ^ 2 + (d * η + 1) * neumannEigenvalue L j + η := by
  rw [modalLinearMatrix_det, equilibriumJacobian_trivial_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Theorem 4(a)** (`main.tex`, line 447): for `0 < d` and `0 < η`, the trivial homogeneous
steady state `E₀ = (0, 0)` is Hurwitz stable on every Neumann eigenmode `j : ℕ`. -/
theorem modalLinearMatrix_trivial_isHurwitzStable {σ η α β γ d L : ℝ}
    (hd : 0 < d) (hη : 0 < η) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L 0 0 j).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, modalLinearMatrix_trivial_trace,
    modalLinearMatrix_trivial_det]
  have hk : 0 ≤ neumannEigenvalue L j := neumannEigenvalue_nonneg L j
  have hk_tr : 0 ≤ (1 + d) * neumannEigenvalue L j := mul_nonneg (by linarith) hk
  have hk_lin : 0 ≤ (d * η + 1) * neumannEigenvalue L j := mul_nonneg (by positivity) hk
  have hk_sq : 0 ≤ d * neumannEigenvalue L j ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-! ### 4. §3.2 Theorem 4(b): Semi-Trivial Equilibria `E₂`, `E₁` and Counterexample -/

/-- Along the predator-free axis `v = 0` at any root `P(u) = 0` with `α + u ≠ 0`,
`equilibriumJacobian` is upper triangular with diagonal entries `σ u (1 - 2 u)` and
`γ u / (α + u) - 1` (`main.tex`, line 482, restoring the minus sign in entry `(0, 1)`). -/
theorem equilibriumJacobian_axial_eq {σ η α β γ u : ℝ}
    (hP : axialPoly σ η u = 0) (hαu : α + u ≠ 0) :
    equilibriumJacobian σ η α β γ u 0 =
      !![σ * u * (1 - 2 * u), -(u / (α + u));
         0, γ * u / (α + u) - 1] := by
  rw [axialPoly_apply] at hP
  ext i k
  fin_cases i <;> fin_cases k
  · simp [equilibriumJacobian_def]; linear_combination hP
  · simp [equilibriumJacobian_def]; field_simp [hαu]
  · simp [equilibriumJacobian_def]
  · simp [equilibriumJacobian_def]

/-- **Theorem 4(b), `E₂` positive eigenvalue** (`main.tex`, line 448): for `0 < η` and `4 * η < σ`,
the mode-`0` linearization matrix at `E₂ = (axialRoot₂ σ η, 0)` always admits the strictly positive
real eigenvalue `λ₁ = σ u₂ (1 - 2 u₂) > 0`. -/
theorem modalLinearMatrix_axialRoot₂_pos_eigenvalue {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) :
    let u₂ := axialRoot₂ σ η
    let lam := σ * u₂ * (1 - 2 * u₂)
    0 < lam ∧
      aeval (lam : ℂ) (modalLinearMatrix σ η α β γ d L u₂ 0 0).charpoly = 0 := by
  obtain ⟨hσ_pos, _, _⟩ := axialDisc_pos hη hσ
  obtain ⟨hu2_pos, hu2_half, _, _, _, hP2, _⟩ := axialRoots_bounds_and_poly hη hσ
  set u₂ := axialRoot₂ σ η
  set lam := σ * u₂ * (1 - 2 * u₂)
  have hlam_pos : 0 < lam := mul_pos (mul_pos hσ_pos hu2_pos) (by linarith)
  refine ⟨hlam_pos, ?_⟩
  rw [modalLinearMatrix_zero]
  have hJ00 : equilibriumJacobian σ η α β γ u₂ 0 0 0 = lam := by
    rw [axialPoly_apply] at hP2
    simp only [equilibriumJacobian_def, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero,
      zero_div, sub_zero, lam]
    linear_combination hP2
  have hJ10 : equilibriumJacobian σ η α β γ u₂ 0 1 0 = 0 := by simp [equilibriumJacobian_def]
  have heval : (equilibriumJacobian σ η α β γ u₂ 0).charpoly.eval lam = 0 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, hJ00, hJ10, mul_zero,
      sub_zero]; ring
  have hcast : aeval (algebraMap ℝ ℂ lam) (equilibriumJacobian σ η α β γ u₂ 0).charpoly =
      algebraMap ℝ ℂ ((equilibriumJacobian σ η α β γ u₂ 0).charpoly.eval lam) := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  change aeval (algebraMap ℝ ℂ lam) (equilibriumJacobian σ η α β γ u₂ 0).charpoly = 0
  rw [hcast, heval, map_zero]

/-- **Theorem 4(b), `E₂` instability**: for `0 < η` and `4 * η < σ`, `E₂ = (axialRoot₂ σ η, 0)` is
never Hurwitz stable on mode `j = 0`. -/
theorem modalLinearMatrix_axialRoot₂_not_isHurwitzStable {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) :
    ¬ (modalLinearMatrix σ η α β γ d L (axialRoot₂ σ η) 0 0).IsHurwitzStable := by
  intro hstab
  obtain ⟨hlam_pos, hroot⟩ :=
    modalLinearMatrix_axialRoot₂_pos_eigenvalue (α := α) (β := β) (γ := γ) (d := d) (L := L) hη hσ
  have hre := Matrix.isHurwitzStable_iff.mp hstab _ hroot
  rw [Complex.ofReal_re] at hre; linarith

/-- **Theorem 4(b), `E₁` saddle determinant** (`main.tex`, line 486): when `0 < α`, `0 < η`,
`4 * η < σ`, `1 < γ`, and `α / (γ - 1) < axialRoot₁ σ η`, the mode-`0` linearization at
`E₁ = (axialRoot₁ σ η, 0)` has eigenvalues `λ₁ = σ u₁ (1 - 2 u₁) < 0` and
`λ₂ = γ u₁ / (α + u₁) - 1 > 0`, hence strictly negative determinant. -/
theorem modalLinearMatrix_axialRoot₁_det_neg_of_lt {σ η α β γ d L : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hσ : 4 * η < σ) (hγ : 1 < γ)
    (hu₁_gt : α / (γ - 1) < axialRoot₁ σ η) :
    let u₁ := axialRoot₁ σ η
    σ * u₁ * (1 - 2 * u₁) < 0 ∧
      0 < γ * u₁ / (α + u₁) - 1 ∧
      (modalLinearMatrix σ η α β γ d L u₁ 0 0).det < 0 := by
  obtain ⟨hσ_pos, _, _⟩ := axialDisc_pos hη hσ
  obtain ⟨_, _, hu1_half, _, hP1, _, _⟩ := axialRoots_bounds_and_poly hη hσ
  set u₁ := axialRoot₁ σ η
  have hαu1 : 0 < α + u₁ := by linarith
  have hlam1 : σ * u₁ * (1 - 2 * u₁) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hσ_pos (by linarith)) (by linarith)
  have hα_lt : α < u₁ * (γ - 1) := (div_lt_iff₀ (sub_pos.mpr hγ)).mp hu₁_gt
  have hlam2 : 0 < γ * u₁ / (α + u₁) - 1 := by
    rw [sub_pos, one_lt_div hαu1]; linarith
  refine ⟨hlam1, hlam2, ?_⟩
  rw [modalLinearMatrix_zero, equilibriumJacobian_axial_eq hP1 hαu1.ne', Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos hlam1 hlam2

/-- Mode-`0` instability of `E₁ = (axialRoot₁ σ η, 0)` whenever `1 < γ` and
`α / (γ - 1) < axialRoot₁ σ η`. -/
theorem modalLinearMatrix_axialRoot₁_not_isHurwitzStable_of_lt {σ η α β γ d L : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hσ : 4 * η < σ) (hγ : 1 < γ)
    (hu₁_gt : α / (γ - 1) < axialRoot₁ σ η) :
    ¬ (modalLinearMatrix σ η α β γ d L (axialRoot₁ σ η) 0 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  intro ⟨_, hdet⟩
  linarith [(modalLinearMatrix_axialRoot₁_det_neg_of_lt (β := β) (d := d) (L := L)
    hα hη hσ hγ hu₁_gt).2.2]

/-- Whenever `0 < α`, `0 < η`, `α + 1 < γ`, and `transcriticalThreshold α γ η < σ`, we automatically
have `4 * η < σ` and `axialRoot₂ σ η < α / (γ - 1) < axialRoot₁ σ η`. -/
theorem axialRoot₁_gt_predatorThreshold_of_transcritical {σ η α γ : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hγ : α + 1 < γ) (hσ_tc : transcriticalThreshold α γ η < σ) :
    4 * η < σ ∧ axialRoot₂ σ η < α / (γ - 1) ∧ α / (γ - 1) < axialRoot₁ σ η := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hdenom : 0 < α * (γ - α - 1) := mul_pos hα (by linarith)
  have htc_ge_4η : 4 * η ≤ transcriticalThreshold α γ η := by
    rw [transcriticalThreshold_apply, le_div_iff₀ hdenom]
    nlinarith [sq_nonneg (γ - 2 * α - 1)]
  have hσ : 4 * η < σ := lt_of_le_of_lt htc_ge_4η hσ_tc
  obtain ⟨hσ_pos, _, _⟩ := axialDisc_pos hη hσ
  obtain ⟨_, hu2, hu1, _, _, _, hfac⟩ := axialRoots_bounds_and_poly hη hσ
  have hP_pos : 0 < axialPoly σ η (α / (γ - 1)) := by
    rw [axialPoly_apply]
    rw [transcriticalThreshold_apply, div_lt_iff₀ hdenom] at hσ_tc
    have hid : σ * (α / (γ - 1)) * (1 - α / (γ - 1)) - η =
        (σ * α * (γ - α - 1) - η * (γ - 1) ^ 2) / (γ - 1) ^ 2 := by
      field_simp [hγ1.ne']; ring
    rw [hid]
    exact div_pos (by nlinarith) (sq_pos_of_pos hγ1)
  rw [hfac] at hP_pos
  have hprod_neg : (α / (γ - 1) - axialRoot₁ σ η) * (α / (γ - 1) - axialRoot₂ σ η) < 0 := by
    nlinarith
  refine ⟨hσ, ?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [mul_nonneg_of_nonpos_of_nonpos (show α / (γ - 1) - axialRoot₁ σ η ≤ 0 by linarith)
      (show α / (γ - 1) - axialRoot₂ σ η ≤ 0 by linarith)]
  · by_contra hge; push Not at hge
    linarith [mul_nonneg (show 0 ≤ α / (γ - 1) - axialRoot₁ σ η by linarith)
      (show 0 ≤ α / (γ - 1) - axialRoot₂ σ η by linarith)]

/-- **Repaired Theorem 4(b) for `E₁`** (`main.tex`, line 448): under the feasibility condition
`α + 1 < γ` (including `2 * α + 1 < γ` from §2.2) and `transcriticalThreshold α γ η < σ`,
`E₁ = (axialRoot₁ σ η, 0)` has strictly negative mode-`0` determinant and is unstable. -/
theorem modalLinearMatrix_axialRoot₁_not_isHurwitzStable_of_transcritical
    {σ η α β γ d L : ℝ} (hα : 0 < α) (hη : 0 < η) (hγ : α + 1 < γ)
    (hσ_tc : transcriticalThreshold α γ η < σ) :
    ¬ (modalLinearMatrix σ η α β γ d L (axialRoot₁ σ η) 0 0).IsHurwitzStable := by
  obtain ⟨hσ, _, hu1_gt⟩ := axialRoot₁_gt_predatorThreshold_of_transcritical hα hη hγ hσ_tc
  exact modalLinearMatrix_axialRoot₁_not_isHurwitzStable_of_lt hα hη hσ (by linarith) hu1_gt

/-- **Counterexample to literal Theorem 4(b)** (`arXiv:2302.02582v1`, §3.2): at
`(α, β, γ, η, σ) = (1, 1, 3 / 2, 1, 5)`, all literal hypotheses (`0 < α`, `0 < β`, `1 < γ`,
`0 < η`, `4 * η < σ`, and `transcriticalThreshold α γ η = -1 / 2 < σ`) hold, yet for every `d > 0`,
`L > 0`, and every mode `j : ℕ`, `modalLinearMatrix` at `E₁ = (axialRoot₁ 5 1, 0)` is Hurwitz
stable. -/
theorem modalLinearMatrix_axialRoot₁_stable_counterexample :
    (1 : ℝ) < 3 / 2 ∧
      4 * (1 : ℝ) < 5 ∧
      transcriticalThreshold 1 (3 / 2) 1 = -1 / 2 ∧
      transcriticalThreshold 1 (3 / 2) 1 < 5 ∧
      ∀ {d L : ℝ}, 0 < d → 0 < L → ∀ j : ℕ,
        (modalLinearMatrix 5 1 1 1 (3 / 2) d L (axialRoot₁ 5 1) 0 j).IsHurwitzStable := by
  refine ⟨by norm_num, by norm_num, by rw [transcriticalThreshold_apply]; norm_num,
    by rw [transcriticalThreshold_apply]; norm_num, ?_⟩
  intro d L hd _ j
  obtain ⟨_, _, hu1_half, hu1_one, hP1, _, _⟩ :=
    axialRoots_bounds_and_poly (σ := 5) (η := 1) (by norm_num) (by norm_num)
  set u₁ := axialRoot₁ 5 1
  have hJ := equilibriumJacobian_axial_eq (α := 1) (β := 1) (γ := 3 / 2) hP1 (by linarith)
  have h1 : 5 * u₁ * (1 - 2 * u₁) < 0 := by nlinarith
  have h2 : (3 / 2 : ℝ) * u₁ / (1 + u₁) - 1 < 0 := by
    have hdiv : (3 / 2 : ℝ) * u₁ / (1 + u₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  refine modal_hurwitz_of_neg_diag_pos_det hd ?_ ?_ ?_ j
  · rw [hJ]; simp [h1]
  · rw [hJ]; simp; linarith
  · rw [hJ, Matrix.det_fin_two]; simp [mul_pos_of_neg_of_neg h1 h2]

/-! ### 5. §3.2 Theorem 4(c): Coexistence Equilibrium `E_*` Stability and Counterexamples -/

private lemma interior_predator_nullcline {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    0 < uStar ∧ 0 < vStar ∧ 0 < α + uStar + β * vStar ∧
      β * vStar + α + uStar = γ * uStar ∧
      (σ * uStar * (1 - uStar) - η) * (α + uStar + β * vStar) - vStar = 0 := by
  rw [isInteriorEquilibrium_iff, temporalField_apply, Prod.mk.injEq, reactionF₁_apply,
    reactionF₂_apply] at heq
  dsimp only at heq
  obtain ⟨hu_pos, hv_pos, hF1, hF2⟩ := heq
  have hD_pos : 0 < α + uStar + β * vStar := by positivity
  have hD_eq : β * vStar + α + uStar = γ * uStar := by
    have h1 : γ * uStar * vStar = vStar * (α + uStar + β * vStar) :=
      (div_eq_iff hD_pos.ne').mp (sub_eq_zero.mp hF2)
    nlinarith
  field_simp [hD_pos.ne'] at hF1
  have hfac : uStar * ((σ * uStar * (1 - uStar) - η) * (α + uStar + β * vStar) - vStar) = 0 := by
    linear_combination hF1
  exact ⟨hu_pos, hv_pos, hD_pos, hD_eq, (mul_eq_zero.mp hfac).resolve_left hu_pos.ne'⟩

/-- Nullcline identities and upper bound `u_* < 1` at any interior coexistence equilibrium
`(u_*, v_*)` (`0 < α`, `0 < β`, `0 < σ`, `0 ≤ η`). -/
theorem interiorEquilibrium_identities {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ) (hη : 0 ≤ η)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    0 < uStar ∧ uStar < 1 ∧ 0 < vStar ∧
      α + uStar + β * vStar = γ * uStar ∧
      σ * uStar * (1 - uStar) - η = vStar / (α + uStar + β * vStar) := by
  obtain ⟨hu_pos, hv_pos, hD_pos, hD_eq, hnull1⟩ := interior_predator_nullcline hα hβ heq
  have hnull : σ * uStar * (1 - uStar) - η = vStar / (α + uStar + β * vStar) :=
    (eq_div_iff hD_pos.ne').mpr (by linarith)
  have hu_lt_one : uStar < 1 := by
    have hpos_rhs : 0 < vStar / (α + uStar + β * vStar) := div_pos hv_pos hD_pos
    nlinarith [mul_pos hσ hu_pos]
  exact ⟨hu_pos, hu_lt_one, hv_pos, by linarith, hnull⟩

/-- Exact entrywise comparison between `equilibriumJacobian` (`eq. (10)`) and
`coexistenceJacobian` (`eq. (11)`) at an interior equilibrium `(u_*, v_*)`: entries `(0, 1)`,
`(1, 0)`, and `(1, 1)` coincide, while entry `(0, 0)` of `equilibriumJacobian` equals
`coexistenceJacA10 - (1 - u_*) v_* / (β v_* + α + u_*)²` due to the omitted factor `u_*` in
equation `(11)`. -/
theorem equilibriumJacobian_coexistence_relation {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    let D₀ := β * vStar + α + uStar
    equilibriumJacobian σ η α β γ uStar vStar 0 0 =
        coexistenceJacA10 σ α β uStar vStar - (1 - uStar) * vStar / D₀ ^ 2 ∧
      equilibriumJacobian σ η α β γ uStar vStar 0 1 = coexistenceJacA01 α β uStar vStar ∧
      equilibriumJacobian σ η α β γ uStar vStar 1 0 = coexistenceJacB10 α β γ uStar vStar ∧
      equilibriumJacobian σ η α β γ uStar vStar 1 1 = coexistenceJacB01 α β uStar vStar := by
  obtain ⟨hu_pos, hv_pos, hD_pos, hD_eq, hnull1⟩ := interior_predator_nullcline hα hβ heq
  have hD_comm : α + uStar + β * vStar = β * vStar + α + uStar := by ring
  refine ⟨?_, by simp [equilibriumJacobian_def, coexistenceJacA01_apply, hD_comm], ?_, ?_⟩
  · simp only [equilibriumJacobian_def, coexistenceJacA10_apply, Matrix.of_apply,
      Matrix.cons_val_zero, ← hD_comm]
    field_simp [hD_pos.ne']; linear_combination (α + uStar + β * vStar) * hnull1
  · simp only [equilibriumJacobian_def, coexistenceJacB10_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hD_comm]
    congr 2; ring
  · simp only [equilibriumJacobian_def, coexistenceJacB01_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hD_eq, hD_comm]; field_simp [(show 0 < β * vStar + α + uStar by linarith).ne']; ring

/-- Entry signs and positive determinant for `coexistenceJacobian` whenever `1 / 2 < u_*` and
`spatialStabilityThreshold γ u_* v_* < σ` (`main.tex`, lines 488–493). -/
theorem coexistence_signs_and_det_pos_of_gt_spatialThreshold {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : 1 / 2 < uStar) (hσ_S : spatialStabilityThreshold γ uStar vStar < σ) :
    coexistenceJacA10 σ α β uStar vStar < 0 ∧
      coexistenceJacA01 α β uStar vStar < 0 ∧
      0 < coexistenceJacB10 α β γ uStar vStar ∧
      coexistenceJacB01 α β uStar vStar < 0 ∧
      0 < coexistenceDet σ α β γ uStar vStar := by
  obtain ⟨hu_pos, hv_pos, _, hD_eq, _⟩ := interior_predator_nullcline hα hβ heq
  have hD_pos : 0 < β * vStar + α + uStar := by positivity
  have h2u : 0 < 2 * uStar - 1 := by linarith
  rw [spatialStabilityThreshold_apply, div_lt_iff₀ (by positivity)] at hσ_S
  have ha10 : coexistenceJacA10 σ α β uStar vStar < 0 := by
    rw [coexistenceJacA10_apply, hD_eq]
    have hlt : vStar / (γ * uStar) ^ 2 < uStar * (2 * uStar - 1) * σ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have ha01 : coexistenceJacA01 α β uStar vStar < 0 := by
    rw [coexistenceJacA01_apply]; exact neg_neg_of_pos (div_pos (by positivity) (by positivity))
  have hb10 : 0 < coexistenceJacB10 α β γ uStar vStar := by rw [coexistenceJacB10_apply]; positivity
  have hb01 : coexistenceJacB01 α β uStar vStar < 0 := by
    rw [coexistenceJacB01_apply]; exact neg_neg_of_pos (div_pos (by positivity) hD_pos)
  refine ⟨ha10, ha01, hb10, hb01, ?_⟩
  rw [coexistenceDet_apply]
  nlinarith [mul_pos_of_neg_of_neg ha10 hb01, mul_neg_of_neg_of_pos ha01 hb10]

/-- Hurwitz stability of `coexistenceJacobian` when `1 / 2 < u_*` and `σ > σ_S`. -/
theorem coexistenceJacobian_isHurwitzStable_of_gt_spatialThreshold
    {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : 1 / 2 < uStar) (hσ_S : spatialStabilityThreshold γ uStar vStar < σ) :
    (coexistenceJacobian σ α β γ uStar vStar).IsHurwitzStable := by
  obtain ⟨ha10, _, _, hb01, hdet⟩ :=
    coexistence_signs_and_det_pos_of_gt_spatialThreshold hα hβ hγ heq hu_half hσ_S
  rw [Matrix.isHurwitzStable_fin_two_iff, coexistenceJacobian_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [coexistenceDet_apply] at hdet
  exact ⟨by linarith, hdet⟩

/-- **Theorem 4(c), stability part** (`main.tex`, lines 449 & 493): at any interior equilibrium
`(u_*, v_*)` with `0 ≤ η`, `1 / 2 < u_*`, and `spatialStabilityThreshold γ u_* v_* < σ`,
`modalLinearMatrix σ η α β γ d L u_* v_* j` is Hurwitz stable on every Neumann eigenmode `j : ℕ`. -/
theorem modalLinearMatrix_coexistence_isHurwitzStable
    {σ η α β γ d L uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hd : 0 < d) (hη : 0 ≤ η)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : 1 / 2 < uStar) (hσ_S : spatialStabilityThreshold γ uStar vStar < σ) (j : ℕ) :
    (modalLinearMatrix σ η α β γ d L uStar vStar j).IsHurwitzStable := by
  obtain ⟨ha10, ha01, hb10, hb01, _⟩ :=
    coexistence_signs_and_det_pos_of_gt_spatialThreshold hα hβ hγ heq hu_half hσ_S
  have hσ_pos : 0 < σ := by
    rw [spatialStabilityThreshold_apply] at hσ_S
    have hv_pos : 0 < vStar := (isInteriorEquilibrium_iff _ _ _ _ _ _).mp heq |>.2.1
    have h2u : 0 < 2 * uStar - 1 := by linarith
    linarith [show 0 < vStar / (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) by positivity]
  obtain ⟨_, hu_lt_one, hv_pos, _, _⟩ := interiorEquilibrium_identities hα hβ hσ_pos hη heq
  obtain ⟨hJ00, hJ01, hJ10, hJ11⟩ := equilibriumJacobian_coexistence_relation hα hβ heq
  have hdiff_pos : 0 < (1 - uStar) * vStar / (β * vStar + α + uStar) ^ 2 :=
    div_pos (mul_pos (by linarith) hv_pos) (sq_pos_of_pos (by positivity))
  have hJ00_neg : equilibriumJacobian σ η α β γ uStar vStar 0 0 < 0 := by linarith
  refine modal_hurwitz_of_neg_diag_pos_det hd hJ00_neg (by linarith) ?_ j
  rw [Matrix.det_fin_two, hJ01, hJ10, hJ11]
  nlinarith [mul_pos_of_neg_of_neg hJ00_neg hb01, mul_neg_of_neg_of_pos ha01 hb10]

/-- For the reduced coexistence Jacobian `coexistenceJacobian` (`main.tex`, equation `(11)`), when
`1 / 2 < u_*` and `σ < hopfThresholdExpr α β γ u_* v_*`, the trace `coexistenceTrace` is strictly
positive (`main.tex`, line 495). -/
theorem coexistenceTrace_pos_of_lt_hopfThresholdExpr {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : 1 / 2 < uStar) (hσ_H : σ < hopfThresholdExpr α β γ uStar vStar) :
    0 < coexistenceTrace σ α β uStar vStar := by
  obtain ⟨hu_pos, _, _, hD_eq, _⟩ := interior_predator_nullcline hα hβ heq
  have h2u : 0 < 2 * uStar - 1 := by linarith
  rw [hopfThresholdExpr_apply, lt_div_iff₀ (by positivity)] at hσ_H
  rw [coexistenceTrace_apply, coexistenceJacA10_apply, coexistenceJacB01_apply, hD_eq]
  have hsum : -uStar * (2 * uStar - 1) * σ + vStar / (γ * uStar) ^ 2 +
      -(β * vStar / (γ * uStar)) =
      ((1 - β * (γ * uStar)) * vStar - σ * (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1))) /
        (γ * uStar) ^ 2 := by field_simp [(mul_pos hγ hu_pos).ne']; ring
  rw [hsum, ← hD_eq]
  refine div_pos ?_ (by rw [hD_eq]; exact sq_pos_of_pos (mul_pos hγ hu_pos))
  linarith [show (1 - β * (β * vStar + α + uStar)) * vStar =
    (1 - vStar * β ^ 2 - (α + uStar) * β) * vStar by ring]

/-- Instability of `coexistenceJacobian` whenever `1 / 2 < u_*` and
`σ < hopfThresholdExpr α β γ u_* v_*`. -/
theorem coexistenceJacobian_not_isHurwitzStable_of_lt_hopfThresholdExpr
    {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hu_half : 1 / 2 < uStar) (hσ_H : σ < hopfThresholdExpr α β γ uStar vStar) :
    ¬ (coexistenceJacobian σ α β γ uStar vStar).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, coexistenceJacobian_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htr := coexistenceTrace_pos_of_lt_hopfThresholdExpr hα hβ hγ heq hu_half hσ_H
  rw [coexistenceTrace_apply] at htr
  intro ⟨hneg, _⟩; linarith

/-- Exact mode-`0` trace criterion for `modalLinearMatrix` (`equilibriumJacobian`, equation `(10)`):
when `1 / 2 < u_*`, `0 < (modalLinearMatrix σ η α β γ d L u_* v_* 0).trace` holds if and only if
`σ < (1 - β * γ) * v_* / (γ ^ 2 * u_* ^ 2 * (2 * u_* - 1))`
(`= hopfThresholdExpr α β γ u_* v_* - (1 - u_*) * v_* / (γ ^ 2 * u_* ^ 3 * (2 * u_* - 1))`). -/
theorem modalLinearMatrix_coexistence_zero_trace_pos_iff
    {σ η α β γ d L uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) (hu_half : 1 / 2 < uStar) :
    (0 < (modalLinearMatrix σ η α β γ d L uStar vStar 0).trace ↔
        σ < (1 - β * γ) * vStar / (γ ^ 2 * uStar ^ 2 * (2 * uStar - 1))) ∧
      (1 - β * γ) * vStar / (γ ^ 2 * uStar ^ 2 * (2 * uStar - 1)) =
        hopfThresholdExpr α β γ uStar vStar -
          (1 - uStar) * vStar / (γ ^ 2 * uStar ^ 3 * (2 * uStar - 1)) := by
  obtain ⟨hJ00, _, _, hJ11⟩ := equilibriumJacobian_coexistence_relation hα hβ heq
  obtain ⟨hu_pos, _, _, hD_eq, _⟩ := interior_predator_nullcline hα hβ heq
  have h2u : 0 < 2 * uStar - 1 := by linarith
  have htr_eq : (modalLinearMatrix σ η α β γ d L uStar vStar 0).trace =
      ((1 - β * γ) * vStar - σ * (γ ^ 2 * uStar ^ 2 * (2 * uStar - 1))) / (γ ^ 2 * uStar) := by
    rw [modalLinearMatrix_zero, Matrix.trace_fin_two, hJ00, hJ11, coexistenceJacA10_apply,
      coexistenceJacB01_apply, hD_eq]
    field_simp [hγ.ne', hu_pos.ne']; ring
  refine ⟨by rw [htr_eq, div_pos_iff_of_pos_right (by positivity), sub_pos,
    lt_div_iff₀ (by positivity)], ?_⟩
  rw [hopfThresholdExpr_apply, show 1 - vStar * β ^ 2 - (α + uStar) * β = 1 - β * (γ * uStar)
    by rw [← hD_eq]; ring]
  field_simp [hγ.ne', hu_pos.ne', h2u.ne']; ring

/-- **Theorem 4(c), exact mode-`0` Hopf instability**: at any interior equilibrium `(u_*, v_*)` with
`1 / 2 < u_*` and `σ < (1 - β * γ) * v_* / (γ ^ 2 * u_* ^ 2 * (2 * u_* - 1))`,
`(modalLinearMatrix σ η α β γ d L u_* v_* 0).trace > 0`, hence mode `0` is unstable. -/
theorem modalLinearMatrix_coexistence_zero_not_isHurwitzStable
    {σ η α β γ d L uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (heq : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) (hu_half : 1 / 2 < uStar)
    (hσ : σ < (1 - β * γ) * vStar / (γ ^ 2 * uStar ^ 2 * (2 * uStar - 1))) :
    0 < (modalLinearMatrix σ η α β γ d L uStar vStar 0).trace ∧
      ¬ (modalLinearMatrix σ η α β γ d L uStar vStar 0).IsHurwitzStable := by
  have htr : 0 < (modalLinearMatrix σ η α β γ d L uStar vStar 0).trace :=
    (modalLinearMatrix_coexistence_zero_trace_pos_iff (d := d) (L := L) hα hβ hγ heq hu_half).1.mpr
      hσ
  refine ⟨htr, ?_⟩
  rw [Matrix.isHurwitzStable_fin_two_iff]; intro ⟨hneg, _⟩; linarith

/-- **Rational counterexample to the literal `σ < hopfThresholdExpr` mode-`0` instability claim**:
at `(α, β, γ, η, σ) = (7 / 100, 1 / 5, 6 / 5, 671 / 1800, 3)` with `(u_*, v_*) = (3 / 5, 1 / 4)`,
`1 < γ`, `transcriticalThreshold α γ η < σ`, `IsInteriorEquilibrium σ η α β γ (3 / 5, 1 / 4)`,
`1 / 2 < u_*`, and `σ = 3 < 13375 / 3888 = hopfThresholdExpr α β γ u_* v_*` hold, yet for every
`d > 0`, `L > 0`, and `j : ℕ`, `modalLinearMatrix` is Hurwitz stable. -/
theorem modalLinearMatrix_coexistence_hopfThresholdExpr_gap_counterexample :
    (1 : ℝ) < 6 / 5 ∧
      transcriticalThreshold (7 / 100) (6 / 5) (671 / 1800) < 3 ∧
      IsInteriorEquilibrium 3 (671 / 1800) (7 / 100) (1 / 5) (6 / 5) (3 / 5, 1 / 4) ∧
      (1 / 2 : ℝ) < 3 / 5 ∧
      (3 : ℝ) < hopfThresholdExpr (7 / 100) (1 / 5) (6 / 5) (3 / 5) (1 / 4) ∧
      ∀ {d L : ℝ}, 0 < d → 0 < L → ∀ j : ℕ,
        Matrix.IsHurwitzStable
          (modalLinearMatrix 3 (671 / 1800) (7 / 100) (1 / 5) (6 / 5) d L (3 / 5) (1 / 4) j) := by
  refine ⟨by norm_num, by rw [transcriticalThreshold_apply]; norm_num, ?_, by norm_num,
    by rw [hopfThresholdExpr_apply]; norm_num, ?_⟩
  · rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num
  · intro d L hd _ j
    refine modal_hurwitz_of_neg_diag_pos_det hd ?_ ?_ ?_ j
    · simp [equilibriumJacobian_def]; norm_num
    · simp [equilibriumJacobian_def]; norm_num
    · rw [Matrix.det_fin_two]; simp [equilibriumJacobian_def]; norm_num

/-- **Counterexample to Theorem 4(c) without `1 / 2 < u_*`** (`arXiv:2302.02582v1`, §3.2):
at `(α, β, γ, η, σ) = (7 / 100, 1 / 5, 6 / 5, 1 / 10, 16625 / 31104)` with interior equilibrium
`(u_*, v_*) = (9 / 25, 1 / 100)`, `1 < γ`, `transcriticalThreshold α γ η < σ`, and
`spatialStabilityThreshold γ u_* v_* < 0 < σ` (`σ > σ_S`) all hold, yet for `d = 100` and
`L = 10 * π` (`k₁ = 1 / 100`), `(modalLinearMatrix ... 1).det < 0`, so mode `j = 1` is Turing
unstable (`¬ IsHurwitzStable`). -/
theorem modalLinearMatrix_coexistence_turing_counterexample_below_half :
    let α : ℝ := 7 / 100
    let β : ℝ := 1 / 5
    let γ : ℝ := 6 / 5
    let η : ℝ := 1 / 10
    let σ : ℝ := 16625 / 31104
    let uStar : ℝ := 9 / 25
    let vStar : ℝ := 1 / 100
    let d : ℝ := 100
    let L : ℝ := 10 * Real.pi
    1 < γ ∧
      transcriticalThreshold α γ η < σ ∧
      IsInteriorEquilibrium σ η α β γ (uStar, vStar) ∧
      spatialStabilityThreshold γ uStar vStar < σ ∧
      0 < d ∧ 0 < L ∧
      (modalLinearMatrix σ η α β γ d L uStar vStar 1).det < 0 ∧
      ¬ (modalLinearMatrix σ η α β γ d L uStar vStar 1).IsHurwitzStable := by
  dsimp only
  have hk1 : neumannEigenvalue (10 * Real.pi) 1 = 1 / 100 := by
    rw [neumannEigenvalue_apply]
    field_simp [Real.pi_pos.ne']; norm_num
  have hdet1 : (modalLinearMatrix (16625 / 31104) (1 / 10) (7 / 100) (1 / 5) (6 / 5)
      100 (10 * Real.pi) (9 / 25) (1 / 100) 1).det < 0 := by
    rw [modalLinearMatrix_det, hk1, Matrix.det_fin_two]
    simp [equilibriumJacobian_def]; norm_num
  refine ⟨by norm_num, by rw [transcriticalThreshold_apply]; norm_num, ?_,
    by rw [spatialStabilityThreshold_apply]; norm_num, by norm_num,
    mul_pos (by norm_num) Real.pi_pos, hdet1, ?_⟩
  · rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    norm_num
  · rw [Matrix.isHurwitzStable_fin_two_iff]; intro ⟨_, hpos⟩; linarith

/-! ### 6. §4 Stationary 4D Continuation System, Matrix `B`, and Double-Root Criterion -/

/-- **Equivalence between stationary Neumann solutions and the 4D spatial ODE** (`main.tex`, §4,
lines 684–687): for `0 < d` and `0 < L`, `(u, v)` solves `IsNeumannSteadyState σ η α β γ d L u v`
if and only if there exist `w, z : ℝ → ℝ` such that `u, v, w, z` are `C¹` on `[0, L]`, solve
`(u', v', w', z') = (w, z, -F₁(u, v), -F₂(u, v) / d)` on `(0, L)`, and satisfy homogeneous
boundary conditions `w(0) = w(L) = z(0) = z(L) = 0`. -/
theorem isNeumannSteadyState_iff_fourDimFirstOrder {σ η α β γ d L : ℝ}
    (hd : 0 < d) (hL : 0 < L) {u v : ℝ → ℝ} :
    IsNeumannSteadyState σ η α β γ d L u v ↔
      ∃ w z : ℝ → ℝ,
        ContDiffOn ℝ 1 u (Icc 0 L) ∧ ContDiffOn ℝ 1 v (Icc 0 L) ∧
        ContDiffOn ℝ 1 w (Icc 0 L) ∧ ContDiffOn ℝ 1 z (Icc 0 L) ∧
        (∀ x ∈ Ioo 0 L,
          deriv u x = w x ∧ deriv v x = z x ∧
          deriv w x = -reactionF₁ σ η α β (u x) (v x) ∧
          deriv z x = -reactionF₂ α β γ (u x) (v x) / d) ∧
        w 0 = 0 ∧ w L = 0 ∧ z 0 = 0 ∧ z L = 0 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  constructor
  · intro hss
    refine ⟨derivWithin u (Icc 0 L), derivWithin v (Icc 0 L),
      hss.u_c2.of_le (by norm_num), hss.v_c2.of_le (by norm_num),
      hss.u_c2.derivWithin huniq (m := 1) (by norm_num),
      hss.v_c2.derivWithin huniq (m := 1) (by norm_num),
      fun x hx ↦ ?_, hss.u_neumann.1, hss.u_neumann.2, hss.v_neumann.1, hss.v_neumann.2⟩
    have hu_eq : derivWithin u (Icc 0 L) =ᶠ[𝓝 x] deriv u :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hv_eq : derivWithin v (Icc 0 L) =ᶠ[𝓝 x] deriv v :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    refine ⟨hu_eq.self_of_nhds.symm, hv_eq.self_of_nhds.symm, ?_, ?_⟩
    · rw [hu_eq.deriv_eq]; linarith [hss.u_eq x hx]
    · rw [hv_eq.deriv_eq]; have hveq := hss.v_eq x hx; field_simp [hd.ne']; linarith
  · rintro ⟨w, z, hu_c1, hv_c1, hw_c1, hz_c1, hode, hw0, hwL, hz0, hzL⟩
    have hdw_eq : ∀ x ∈ Icc 0 L, derivWithin u (Icc 0 L) x = w x :=
      eqOn_Icc_of_continuousOn_of_eqOn_Ioo hL
        (hu_c1.continuousOn_derivWithin huniq le_rfl) hw_c1.continuousOn
        (fun x hx ↦ by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), (hode x hx).1])
    have hdz_eq : ∀ x ∈ Icc 0 L, derivWithin v (Icc 0 L) x = z x :=
      eqOn_Icc_of_continuousOn_of_eqOn_Ioo hL
        (hv_c1.continuousOn_derivWithin huniq le_rfl) hz_c1.continuousOn
        (fun x hx ↦ by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), (hode x hx).2.1])
    have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L) := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin huniq]
      exact ⟨hu_c1.differentiableOn one_ne_zero, fun h ↦ by simp at h,
        hw_c1.congr fun x hx ↦ hdw_eq x hx⟩
    have hv_c2 : ContDiffOn ℝ 2 v (Icc 0 L) := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
        contDiffOn_succ_iff_derivWithin huniq]
      exact ⟨hv_c1.differentiableOn one_ne_zero, fun h ↦ by simp at h,
        hz_c1.congr fun x hx ↦ hdz_eq x hx⟩
    refine ⟨hu_c2, hv_c2, fun x hx ↦ ?_, fun x hx ↦ ?_,
      ⟨by rw [hdw_eq 0 (left_mem_Icc.mpr hL.le), hw0],
       by rw [hdw_eq L (right_mem_Icc.mpr hL.le), hwL]⟩,
      ⟨by rw [hdz_eq 0 (left_mem_Icc.mpr hL.le), hz0],
       by rw [hdz_eq L (right_mem_Icc.mpr hL.le), hzL]⟩⟩
    · have hev : deriv u =ᶠ[𝓝 x] w :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hode y hy).1
      rw [hev.deriv_eq, (hode x hx).2.2.1]; ring
    · have hev : deriv v =ᶠ[𝓝 x] z :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hode y hy).2.1
      rw [hev.deriv_eq, (hode x hx).2.2.2]; field_simp [hd.ne']; ring

/-- Explicit quartic characteristic polynomial of the 4D spatial linearization matrix
`stationaryLinearMatrixB a10 a01 b10 b01 d` over `ℝ` (`main.tex`, equation `(22)`). -/
theorem stationaryLinearMatrixB_charpoly (a10 a01 b10 b01 d : ℝ) :
    (stationaryLinearMatrixB a10 a01 b10 b01 d).charpoly =
      X ^ 4 + C (a10 + b01 / d) * X ^ 2 + C (a10 * (b01 / d) - a01 * (b10 / d)) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [stationaryLinearMatrixB_def, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Complex characteristic polynomial evaluation of `stationaryLinearMatrixB` (`d ≠ 0`,
`main.tex`, equation `(22)` / `\label{nonconsev}`). -/
theorem stationaryLinearMatrixB_eval_charpoly_complex {a10 a01 b10 b01 d : ℝ} (hd : d ≠ 0)
    (z : ℂ) :
    ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval z =
      (d : ℂ)⁻¹ * ((d : ℂ) * z ^ 4 + ((d * a10 + b01 : ℝ) : ℂ) * z ^ 2 +
        ((a10 * b01 - a01 * b10 : ℝ) : ℂ)) := by
  have hmap : (stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal =
      (stationaryLinearMatrixB a10 a01 b10 b01 d).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, stationaryLinearMatrixB_charpoly]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  change z ^ 4 + ((a10 + b01 / d : ℝ) : ℂ) * z ^ 2 +
      ((a10 * (b01 / d) - a01 * (b10 / d) : ℝ) : ℂ) = _
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  push_cast; field_simp [hdC]

/-- Real characteristic polynomial evaluation of `stationaryLinearMatrixB` (`d ≠ 0`) in terms of
`stationaryDispersionPoly a10 a01 b10 b01 d (λ²)` (`main.tex`, equation `(22)`). -/
theorem stationaryLinearMatrixB_eval_charpoly_real {a10 a01 b10 b01 d : ℝ} (hd : d ≠ 0)
    (lam : ℝ) :
    (stationaryLinearMatrixB a10 a01 b10 b01 d).charpoly.eval lam =
      d⁻¹ * stationaryDispersionPoly a10 a01 b10 b01 d (lam ^ 2) := by
  rw [stationaryLinearMatrixB_charpoly, stationaryDispersionPoly_apply]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]; field_simp [hd]

/-- **Fourfold Hamiltonian-like symmetry of spatial eigenvalues** (`main.tex`, line 699):
if `z ∈ ℂ` is a root of the characteristic polynomial of `stationaryLinearMatrixB`, then `-z`,
`starRingEnd ℂ z`, and `-starRingEnd ℂ z` are also roots (symmetry across both the real and
imaginary axes). -/
theorem stationaryLinearMatrixB_charpoly_fourfold_symmetry (a10 a01 b10 b01 d : ℝ) {z : ℂ}
    (hz : ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval z = 0) :
    let P := ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly
    P.eval (-z) = 0 ∧ P.eval (starRingEnd ℂ z) = 0 ∧ P.eval (-starRingEnd ℂ z) = 0 := by
  have hev : ∀ w : ℂ,
      ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval w =
        w ^ 4 + ((a10 + b01 / d : ℝ) : ℂ) * w ^ 2 +
          ((a10 * (b01 / d) - a01 * (b10 / d) : ℝ) : ℂ) := fun w ↦ by
    have hmap : (stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal =
        (stationaryLinearMatrixB a10 a01 b10 b01 d).map (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, stationaryLinearMatrixB_charpoly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]; rfl
  have hneg : ∀ w : ℂ,
      ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval (-w) =
        ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval w :=
    fun w ↦ by rw [hev (-w), hev w]; ring
  have hconj : ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval
      (starRingEnd ℂ z) = 0 := by
    rw [hev (starRingEnd ℂ z)]
    have h1 : (starRingEnd ℂ z) ^ 4 + ((a10 + b01 / d : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2 +
          ((a10 * (b01 / d) - a01 * (b10 / d) : ℝ) : ℂ) =
        starRingEnd ℂ (z ^ 4 + ((a10 + b01 / d : ℝ) : ℂ) * z ^ 2 +
          ((a10 * (b01 / d) - a01 * (b10 / d) : ℝ) : ℂ)) := by
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    rw [h1, ← hev z, hz, map_zero]
  exact ⟨by rw [hneg, hz], hconj, by rw [hneg, hconj]⟩

/-- **Double-root criterion for `stationaryDispersionPoly`** (`main.tex`, equation `(23)` /
`\label{tureqn}`, lines 700–704): for `0 < d`, `stationaryDispersionPoly a10 a01 b10 b01 d` factors
as `d * (μ - μ₀)²` if and only if `a10 * b01 - a01 * b10 = (d * a10 + b01)² / (4 * d)` and
`μ₀ = -(d * a10 + b01) / (2 * d)`. -/
theorem stationaryDispersionPoly_double_root_iff {a10 a01 b10 b01 d μ₀ : ℝ} (hd : 0 < d) :
    (∀ μ : ℝ, stationaryDispersionPoly a10 a01 b10 b01 d μ = d * (μ - μ₀) ^ 2) ↔
      a10 * b01 - a01 * b10 = (d * a10 + b01) ^ 2 / (4 * d) ∧
        μ₀ = -(d * a10 + b01) / (2 * d) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
    simp only [stationaryDispersionPoly_apply] at h0 h1 hm1
    have hμ₀ : μ₀ = -(d * a10 + b01) / (2 * d) := by field_simp [hd.ne']; linarith
    exact ⟨by rw [hμ₀] at h0; field_simp [hd.ne'] at h0 ⊢; linarith, hμ₀⟩
  · rintro ⟨hdet, rfl⟩ μ
    rw [stationaryDispersionPoly_apply, hdet]; field_simp [hd.ne']; ring

/-- Exact complex characteristic polynomial `(X² + K)²` of `stationaryLinearMatrixB` at the
double-root threshold (`0 < d`, `K = (d a₁₀ + b₀₁) / (2 d)`). -/
theorem stationaryLinearMatrixB_charpoly_at_double_root {a10 a01 b10 b01 d : ℝ} (hd : 0 < d)
    (hdet : a10 * b01 - a01 * b10 = (d * a10 + b01) ^ 2 / (4 * d)) :
    let K := (d * a10 + b01) / (2 * d)
    ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly =
      (X ^ 2 + C (K : ℂ)) ^ 2 := by
  intro K
  have hreal : (stationaryLinearMatrixB a10 a01 b10 b01 d).charpoly = (X ^ 2 + C K) ^ 2 := by
    rw [stationaryLinearMatrixB_charpoly]
    have hc1 : a10 + b01 / d = 2 * K := by dsimp [K]; field_simp [hd.ne']
    have hc0 : a10 * (b01 / d) - a01 * (b10 / d) = K ^ 2 := by
      have hdiv : a10 * (b01 / d) - a01 * (b10 / d) = (a10 * b01 - a01 * b10) / d := by ring
      rw [hdiv, hdet]; dsimp [K]; field_simp [hd.ne']; ring
    rw [hc1, hc0]; simp only [map_mul, map_ofNat, map_pow]; ring
  have hmap : (stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal =
      (stationaryLinearMatrixB a10 a01 b10 b01 d).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, hreal]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl

/-- **Turing bifurcation spatial spectrum** (`0 < K := (d * a10 + b01) / (2 * d)`, `μ₀ = -K < 0`):
at the double-root threshold `D = (d a₁₀ + b₀₁)² / (4 d)` with `0 < K`, the complex characteristic
polynomial of `stationaryLinearMatrixB` factors into double purely imaginary conjugate roots
`± i √K` (`(X - i √K)² (X + i √K)²`), with no real eigenvalues (`main.tex` lines 700–711,
correcting the sign convention of `K`). -/
theorem stationaryLinearMatrixB_turing_double_imaginary_roots {a10 a01 b10 b01 d : ℝ}
    (hd : 0 < d) (hdet : a10 * b01 - a01 * b10 = (d * a10 + b01) ^ 2 / (4 * d))
    (hK : 0 < (d * a10 + b01) / (2 * d)) :
    let K := (d * a10 + b01) / (2 * d)
    let ω := Real.sqrt K
    0 < ω ∧
      ((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly =
        (X - C (Complex.I * (ω : ℂ))) ^ 2 * (X + C (Complex.I * (ω : ℂ))) ^ 2 ∧
      ∀ lam : ℝ, (stationaryLinearMatrixB a10 a01 b10 b01 d).charpoly.eval lam ≠ 0 := by
  set K := (d * a10 + b01) / (2 * d)
  set ω := Real.sqrt K
  have hω_sq : (ω : ℂ) ^ 2 = (K : ℂ) := by exact_mod_cast Real.sq_sqrt hK.le
  refine ⟨Real.sqrt_pos.mpr hK, ?_, ?_⟩
  · rw [stationaryLinearMatrixB_charpoly_at_double_root hd hdet]
    have hquad : (X : ℂ[X]) ^ 2 + C (K : ℂ) =
        (X - C (Complex.I * (ω : ℂ))) * (X + C (Complex.I * (ω : ℂ))) := by
      have hval : (Complex.I * (ω : ℂ)) ^ 2 = -(K : ℂ) := by rw [mul_pow, Complex.I_sq, hω_sq]; ring
      have hC : C (Complex.I * (ω : ℂ)) ^ 2 = -C (K : ℂ) := by rw [← map_pow, hval, map_neg]
      linear_combination hC
    rw [hquad, mul_pow]
  · intro lam h0
    rw [stationaryLinearMatrixB_eval_charpoly_real hd.ne' lam] at h0
    have hdisp := (stationaryDispersionPoly_double_root_iff (μ₀ := -K) hd).mpr
      ⟨hdet, by dsimp [K]; ring⟩ (lam ^ 2)
    rw [hdisp] at h0
    have : 0 < lam ^ 2 - -K := by nlinarith [sq_nonneg lam]
    have : 0 < d⁻¹ * (d * (lam ^ 2 - -K) ^ 2) := by positivity
    linarith

/-- **Belyakov–Devaney transition spatial spectrum** (`K := (d * a10 + b01) / (2 * d) < 0`,
`μ₀ = -K > 0`): at the double-root threshold `D = (d a₁₀ + b₀₁)² / (4 d)` with `K < 0`, the real
characteristic polynomial of `stationaryLinearMatrixB` factors into double nonzero real roots
`± √(-K)` (`(X - √(-K))² (X + √(-K))²`). -/
theorem stationaryLinearMatrixB_bd_double_real_roots {a10 a01 b10 b01 d : ℝ}
    (hd : 0 < d) (hdet : a10 * b01 - a01 * b10 = (d * a10 + b01) ^ 2 / (4 * d))
    (hK : (d * a10 + b01) / (2 * d) < 0) :
    let K := (d * a10 + b01) / (2 * d)
    let κ := Real.sqrt (-K)
    0 < κ ∧
      (stationaryLinearMatrixB a10 a01 b10 b01 d).charpoly =
        (X - C κ) ^ 2 * (X + C κ) ^ 2 := by
  set K := (d * a10 + b01) / (2 * d)
  set κ := Real.sqrt (-K)
  have hnegK : 0 < -K := neg_pos.mpr hK
  have hκ_sq : κ ^ 2 = -K := Real.sq_sqrt hnegK.le
  refine ⟨Real.sqrt_pos.mpr hnegK, ?_⟩
  rw [stationaryLinearMatrixB_charpoly]
  have hc1 : a10 + b01 / d = -2 * κ ^ 2 := by rw [hκ_sq]; dsimp [K]; field_simp [hd.ne']
  have hc0 : a10 * (b01 / d) - a01 * (b10 / d) = κ ^ 4 := by
    have hdiv : a10 * (b01 / d) - a01 * (b10 / d) = (a10 * b01 - a01 * b10) / d := by ring
    have hK2 : K ^ 2 = κ ^ 4 := by nlinarith [hκ_sq]
    rw [hdiv, hdet, ← hK2]; dsimp [K]; field_simp [hd.ne']; ring
  rw [hc1, hc0]; simp only [map_neg, map_mul, map_ofNat, map_pow]; ring

/-- **Spatial mode branch-point equation** (`main.tex`, §4.1, line 759, with the corrected
`- (d a₁₀ + b₀₁)` sign from `z = i n π / L`, `z² = -(n π / L)²`): for `0 < d`, `i n π / L` is an
eigenvalue of `stationaryLinearMatrixB a10 a01 b10 b01 d` if and only if
`d * (n * π / L) ^ 4 - (d * a10 + b01) * (n * π / L) ^ 2 + (a10 * b01 - a01 * b10) = 0`, matching
`stationaryDispersionPoly a10 a01 b10 b01 d (-neumannEigenvalue L n)`. -/
theorem stationaryLinearMatrixB_mode_branchPoint_iff {a10 a01 b10 b01 d : ℝ}
    (hd : 0 < d) (L : ℝ) (n : ℕ) :
    let ω := (n : ℝ) * Real.pi / L
    (((stationaryLinearMatrixB a10 a01 b10 b01 d).map Complex.ofReal).charpoly.eval
        (Complex.I * (ω : ℂ)) = 0 ↔
      d * ω ^ 4 - (d * a10 + b01) * ω ^ 2 + (a10 * b01 - a01 * b10) = 0) ∧
    stationaryDispersionPoly a10 a01 b10 b01 d (-neumannEigenvalue L n) =
      d * ω ^ 4 - (d * a10 + b01) * ω ^ 2 + (a10 * b01 - a01 * b10) := by
  intro ω
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_⟩
  · rw [stationaryLinearMatrixB_eval_charpoly_complex hd.ne', mul_eq_zero,
      inv_eq_zero, or_iff_right hdC]
    have hz2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    have hz4 : (Complex.I * (ω : ℂ)) ^ 4 = ((ω ^ 4 : ℝ) : ℂ) := by
      push_cast
      rw [mul_pow, show Complex.I ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
      ring
    rw [hz2, hz4]
    norm_cast
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [stationaryDispersionPoly_apply, neumannEigenvalue_apply]
    dsimp only [ω]; ring

/-- **Absence of Turing instability for Holling type-II (`β = 0`)** (`main.tex`, Appendix C,
line 1136): at any interior coexistence equilibrium `(u_*, v_*)` with `β = 0` (`0 < α`) that is
temporally Hurwitz stable, `modalLinearMatrix` is Hurwitz stable across every spatial mode `j : ℕ`
for all `d > 0` and `L : ℝ`. -/
theorem modalLinearMatrix_zero_beta_isHurwitzStable {σ η α γ d L uStar vStar : ℝ}
    (hα : 0 < α) (hd : 0 < d) (hE : IsInteriorEquilibrium σ η α 0 γ (uStar, vStar))
    (hstab : (equilibriumJacobian σ η α 0 γ uStar vStar).IsHurwitzStable) (j : ℕ) :
    (modalLinearMatrix σ η α 0 γ d L uStar vStar j).IsHurwitzStable := by
  obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α 0 γ (uStar, vStar)).mp hE
  have hden : 0 < α + uStar := add_pos hα hu
  have hF2 : reactionF₂ α 0 γ uStar vStar = 0 := by simpa using congrArg Prod.snd hF
  rw [reactionF₂_apply, zero_mul, add_zero] at hF2
  have h11 : equilibriumJacobian σ η α 0 γ uStar vStar 1 1 = 0 := by
    rw [equilibriumJacobian_def]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, mul_zero,
      add_zero, zero_div, sub_zero]
    have hmul : vStar * (γ * uStar / (α + uStar) - 1) = 0 := by
      field_simp [hden.ne'] at hF2 ⊢; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hv.ne'
  obtain ⟨htr0, hdet0⟩ := (Matrix.isHurwitzStable_fin_two_iff _).mp hstab
  have h00 : equilibriumJacobian σ η α 0 γ uStar vStar 0 0 < 0 := by
    rw [Matrix.trace_fin_two, h11, add_zero] at htr0; exact htr0
  rw [Matrix.isHurwitzStable_fin_two_iff, modalLinearMatrix_trace, modalLinearMatrix_det, h11,
    add_zero]
  have hk : 0 ≤ neumannEigenvalue L j := neumannEigenvalue_nonneg L j
  have hk_tr : 0 ≤ (1 + d) * neumannEigenvalue L j := mul_nonneg (by linarith) hk
  have hk_sq : 0 ≤ d * neumannEigenvalue L j ^ 2 := by positivity
  have hk_lin : d * equilibriumJacobian σ η α 0 γ uStar vStar 0 0 * neumannEigenvalue L j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hd h00).le hk
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2302_02582
