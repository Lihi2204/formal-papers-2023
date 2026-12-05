module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Marco Di Renzo, Bruno Clerckx, "A Universal Framework for Multiport Network Analysis of
   Reconfigurable Intelligent Surfaces", arXiv:2311.10561 (v2),
   https://arxiv.org/abs/2311.10561. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10561.Defs
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.Combinatorics.ElectricalNetwork.AdmittanceMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases

/-!
# RIS Architectures, Parameter Equivalences, and Counterexamples

This module formalizes Section VI-A (`sec:architecture-optimization` / `RIS Architectures`),
Table III (`tab:architectures`), equation `eq:Yij`, footnote `^\star`, and the group-size formula
(`N_G = N / G` vs `N_I / G`) from *A Universal Framework for Multiport Network Analysis of
Reconfigurable Intelligent Surfaces* (`arXiv:2311.10561v2`). All results are proved under standard
Lean axioms.

## Main declarations

- `graphSusceptanceMatrix`, `graphAdmittanceMatrix`: circuit graph admittance matrix (`eq:Yij`),
  bridged to `ElectricalNetwork.admittanceMatrix` via
  `graphAdmittanceMatrix_eq_electricalNetwork_admittanceMatrix`.
- `IsSingleConnectedZ`, `IsSingleConnectedY`, `IsSingleConnectedS`: single-connected RIS.
- `IsFullyConnectedZ`, `IsFullyConnectedY`, `IsFullyConnectedS`: fully-connected BD-RIS, together
  with reciprocity and losslessness projections (`IsFullyConnectedZ.transpose_eq_self`,
  `IsFullyConnectedY.transpose_eq_self`, `IsFullyConnectedS.mem_unitaryGroup`,
  `IsFullyConnectedS.transpose_eq_self`).
- `IsGroupConnectedZ`, `IsGroupConnectedY`, `IsGroupConnectedS`: group-connected BD-RIS.
- `IsTreeConnectedY`, `IsForestConnectedY`: tree- and forest-connected BD-RIS (`IsTridiagonal`).
- Z/Y/S equivalences, hierarchy inclusions, `graphAdmittanceMatrix_is*Y` characterizations across
  all five Table III architectures, `tridiagonal_footnote_counterexample`, and
  `groupSize_erratum_counterexample`.

## Source correspondence

- `main.tex`, Section VI-A (lines 1066–1146), Table III (`tab:architectures`, lines 1074–1125,
  footnote `^\star` at `main.tex:1123`), and `eq:Yij` (lines 1131–1135).

## Formalization Notes

- `main.tex:1142` (`arXiv:2311.10561v2`) writes `N_G = N / G`, where `N = N_T + N_I + N_R`
  (`main.tex:174`), instead of `N_G = N_I / G` (still unfixed in `v2`); refuted in
  `groupSize_erratum_counterexample` and `groupSize_erratum_witness`, with the corrected relation
  in `groupSize_eq_div`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10561

open Matrix

/-! ### Private Helpers -/

private theorem matrix_inv_smul_c {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix ι ι ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact inv_eq_right_inv <| by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
        mul_nonsing_inv _ hA]
  · have hcA : ¬ IsUnit (c • A).det := fun h ↦ hA <| by
      rw [det_smul, IsUnit.mul_iff] at h; exact h.2
    rw [nonsing_inv_apply_not_isUnit _ hcA, nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem map_ofReal_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  have hdet : IsUnit (A.map Complex.ofReal).det ↔ IsUnit A.det := by
    have hd : (A.map Complex.ofReal).det = (A.det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom A).symm
    rw [hd, isUnit_iff_ne_zero, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
  by_cases hA : IsUnit A.det
  · refine inv_eq_right_inv ?_
    rw [show A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (A * A⁻¹).map Complex.ofReal by
      ext i j; simp [Matrix.mul_apply], mul_nonsing_inv _ hA]
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  · rw [nonsing_inv_apply_not_isUnit _ (hdet.not.mpr hA), nonsing_inv_apply_not_isUnit _ hA]
    ext i j; simp

private theorem map_ofReal_isHermitian_of_symmetric {ι : Type*} (X : Matrix ι ι ℝ)
    (hX : Xᵀ = X) : (X.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simpa [Matrix.transpose_apply] using congr_arg Complex.ofReal (congr_fun (congr_fun hX i) j)

private theorem I_smul_diagonal_ofReal {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    Complex.I • diagonal (fun i ↦ (x i : ℂ)) = diagonal (fun i ↦ Complex.I * (x i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private theorem exists_mem_Ico_exp_I_mul_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) = z := by
  have hnorm := Complex.norm_mul_exp_arg_mul_I z; rw [hz, Complex.ofReal_one, one_mul] at hnorm
  by_cases harg : 0 ≤ Complex.arg z
  · exact ⟨Complex.arg z, ⟨harg, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩,
      by rwa [mul_comm]⟩
  · refine ⟨Complex.arg z + 2 * Real.pi,
      ⟨by linarith [Real.pi_pos, Complex.neg_pi_lt_arg z], by linarith [lt_of_not_ge harg]⟩, ?_⟩
    rwa [show Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) =
      Complex.arg z * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem cayley_unit_circle_norm {x Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) :
    ‖(Complex.I * (x : ℂ) - (Z₀ : ℂ)) / (Complex.I * (x : ℂ) + (Z₀ : ℂ))‖ = 1 := by
  have hden : Complex.I * (x : ℂ) + (Z₀ : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h; simp [hZ₀] at hre
  have hconj : Complex.I * (x : ℂ) - (Z₀ : ℂ) =
      -(starRingEnd ℂ (Complex.I * (x : ℂ) + (Z₀ : ℂ))) := Complex.ext (by simp) (by simp)
  rw [norm_div, hconj, norm_neg, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]

private theorem unit_circle_cayley_inv_purelyImaginary {d : ℂ} (hd_norm : ‖d‖ = 1)
    (hd_ne : d ≠ 1) : (1 + d) / (1 - d) = Complex.I * ((2 * d.im / ‖1 - d‖ ^ 2 : ℝ) : ℂ) := by
  have h1d_c : (1 - starRingEnd ℂ d) ≠ 0 := fun h ↦ sub_ne_zero.mpr hd_ne.symm <| by
    simpa using congr_arg (starRingEnd ℂ) h
  have hmul_c : d * starRingEnd ℂ d = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd_norm]; norm_num
  have hnum : (1 + d) * (1 - starRingEnd ℂ d) = Complex.I * ((2 * d.im : ℝ) : ℂ) := by
    calc (1 + d) * (1 - starRingEnd ℂ d) = d - starRingEnd ℂ d := by linear_combination -hmul_c
      _ = Complex.I * ((2 * d.im : ℝ) : ℂ) := Complex.ext (by simp) (by simp; ring)
  have hden : (1 - d) * (1 - starRingEnd ℂ d) = ((‖1 - d‖ ^ 2 : ℝ) : ℂ) := by
    rw [show 1 - starRingEnd ℂ d = starRingEnd ℂ (1 - d) by simp, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [← mul_div_mul_right (1 + d) (1 - d) h1d_c, hnum, hden, mul_div_assoc]
  congr 1; push_cast; rfl

private theorem inv_pred_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ → Prop) (hinv : ∀ M, P M → IsUnit M.det → P M⁻¹)
    {M : Matrix ι ι ℂ} (hdet : IsUnit M.det) : P M ↔ P M⁻¹ :=
  ⟨fun h ↦ hinv M h hdet, fun h ↦ by
    simpa [nonsing_inv_nonsing_inv _ hdet] using
      hinv M⁻¹ h (by rw [det_nonsing_inv]; exact hdet.ringInverse)⟩

private theorem cayley_pred_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (PZ PS : Matrix ι ι ℂ → Prop) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    (hZS : ∀ Z, PZ Z → PS (impedanceToScattering (Z₀ : ℂ) Z))
    (hSZ : ∀ Θ, PS Θ → IsUnit (1 - Θ).det → PZ (scatteringToImpedance (Z₀ : ℂ) Θ)) :
    (∀ Z, IsUnit (Z + (Z₀ : ℂ) • 1).det → (PZ Z ↔ PS (impedanceToScattering (Z₀ : ℂ) Z))) ∧
    (∀ Θ, IsUnit (1 - Θ).det → (PS Θ ↔ PZ (scatteringToImpedance (Z₀ : ℂ) Θ))) := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have h2Z₀ : IsUnit ((2 : ℂ) * (Z₀ : ℂ)) := isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero hZ₀c)
  have hfwd : ∀ Z, IsUnit (Z + (Z₀ : ℂ) • 1).det →
      (PZ Z ↔ PS (impedanceToScattering (Z₀ : ℂ) Z)) := fun Z hdet ↦
    ⟨hZS Z, fun hS ↦ by
      have h1s : IsUnit (1 - impedanceToScattering (Z₀ : ℂ) Z).det := by
        rw [one_sub_impedanceToScattering hdet, det_smul, det_nonsing_inv]
        exact (h2Z₀.pow _).mul hdet.ringInverse
      simpa [scatteringToImpedance_impedanceToScattering hZ₀c hdet] using hSZ _ hS h1s⟩
  refine ⟨hfwd, fun Θ hdet ↦ ?_⟩
  have hadd : IsUnit (scatteringToImpedance (Z₀ : ℂ) Θ + (Z₀ : ℂ) • 1).det := by
    rw [show scatteringToImpedance (Z₀ : ℂ) Θ + (Z₀ : ℂ) • 1 = ((2 : ℂ) * (Z₀ : ℂ)) • (1 - Θ)⁻¹ by
        rw [scatteringToImpedance_eq_two_mul_inv_sub hdet]; ext i j; simp,
      det_smul, det_nonsing_inv]
    exact (h2Z₀.pow _).mul hdet.ringInverse
  rw [hfwd _ hadd, impedanceToScattering_scatteringToImpedance hZ₀c hdet]

/-! ### 1. Circuit Graph Admittance Matrix (`eq:Yij`) -/

section Graph
variable {ιI : Type*} [Fintype ιI] [DecidableEq ιI]

/-- Real susceptance matrix of a multiport network with ground susceptances `b_gnd` and edge
susceptances `b_edge`. -/
def graphSusceptanceMatrix (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ) : Matrix ιI ιI ℝ :=
  Matrix.of fun i j ↦
    if i = j then b_gnd i + ∑ k ∈ Finset.univ.erase i, b_edge i k else -b_edge i j
theorem graphSusceptanceMatrix_def (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ) :
    graphSusceptanceMatrix b_gnd b_edge = Matrix.of fun i j ↦
      if i = j then b_gnd i + ∑ k ∈ Finset.univ.erase i, b_edge i k else -b_edge i j := by rfl
@[simp] theorem graphSusceptanceMatrix_apply_diag (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ)
    (i : ιI) : graphSusceptanceMatrix b_gnd b_edge i i =
      b_gnd i + ∑ k ∈ Finset.univ.erase i, b_edge i k := by simp [graphSusceptanceMatrix]
@[simp] theorem graphSusceptanceMatrix_apply_ne (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ)
    {i j : ιI} (hij : i ≠ j) : graphSusceptanceMatrix b_gnd b_edge i j = -b_edge i j := by
  simp [graphSusceptanceMatrix, hij]

/-- Circuit graph admittance matrix `Y_I` (`eq:Yij`): diagonal entry
`y_gnd i + ∑_{k ≠ i} y_edge i k` and off-diagonal entry `-y_edge i j`. -/
def graphAdmittanceMatrix (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ) : Matrix ιI ιI ℂ :=
  Matrix.of fun i j ↦
    if i = j then y_gnd i + ∑ k ∈ Finset.univ.erase i, y_edge i k else -y_edge i j
theorem graphAdmittanceMatrix_def (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ) :
    graphAdmittanceMatrix y_gnd y_edge = Matrix.of fun i j ↦
      if i = j then y_gnd i + ∑ k ∈ Finset.univ.erase i, y_edge i k else -y_edge i j := by rfl
@[simp] theorem graphAdmittanceMatrix_apply_diag (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ)
    (i : ιI) : graphAdmittanceMatrix y_gnd y_edge i i =
      y_gnd i + ∑ k ∈ Finset.univ.erase i, y_edge i k := by simp [graphAdmittanceMatrix]
@[simp] theorem graphAdmittanceMatrix_apply_ne (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ)
    {i j : ιI} (hij : i ≠ j) : graphAdmittanceMatrix y_gnd y_edge i j = -y_edge i j := by
  simp [graphAdmittanceMatrix, hij]

theorem graphAdmittanceMatrix_transpose_iff (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ) :
    (graphAdmittanceMatrix y_gnd y_edge)ᵀ = graphAdmittanceMatrix y_gnd y_edge ↔
      ∀ i j, i ≠ j → y_edge i j = y_edge j i := by
  refine ⟨fun h i j hij ↦ by
    simpa [Matrix.transpose_apply, hij, hij.symm] using congr_fun (congr_fun h j) i, fun hs ↦ ?_⟩
  ext i j; by_cases h : i = j <;> simp [Matrix.transpose_apply, h, Ne.symm, hs]

theorem graphAdmittanceMatrix_transpose_eq (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ)
    (hsym : ∀ i j, y_edge i j = y_edge j i) :
    (graphAdmittanceMatrix y_gnd y_edge)ᵀ = graphAdmittanceMatrix y_gnd y_edge :=
  (graphAdmittanceMatrix_transpose_iff y_gnd y_edge).mpr fun i j _ ↦ hsym i j

theorem graphSusceptanceMatrix_transpose_eq (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ)
    (hsym : ∀ i j, b_edge i j = b_edge j i) :
    (graphSusceptanceMatrix b_gnd b_edge)ᵀ = graphSusceptanceMatrix b_gnd b_edge := by
  ext i j; by_cases h : i = j <;> simp [Matrix.transpose_apply, h, Ne.symm, hsym i j]

theorem graphAdmittanceMatrix_purelyImaginary {y_gnd : ιI → ℂ} {y_edge : ιI → ιI → ℂ}
    (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ) (hgnd : ∀ i, y_gnd i = Complex.I * (b_gnd i : ℂ))
    (hedge : ∀ i j, y_edge i j = Complex.I * (b_edge i j : ℂ)) :
    graphAdmittanceMatrix y_gnd y_edge =
      Complex.I • (graphSusceptanceMatrix b_gnd b_edge).map Complex.ofReal := by
  ext i j; by_cases h : i = j
  · subst h; simp [hgnd, hedge, ← Finset.mul_sum, ← mul_add]
  · simp [h, hedge i j]

theorem graphAdmittanceMatrix_isDiagonal (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ) :
    (∀ i j, i ≠ j → graphAdmittanceMatrix y_gnd y_edge i j = 0) ↔
      ∀ i j, i ≠ j → y_edge i j = 0 :=
  ⟨fun h i j hij ↦ by simpa [hij] using h i j hij, fun h i j hij ↦ by simp [hij, h i j hij]⟩

theorem graphAdmittanceMatrix_eq_diagonal (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ)
    (hzero : ∀ i j, i ≠ j → y_edge i j = 0) :
    graphAdmittanceMatrix y_gnd y_edge = diagonal y_gnd := by
  ext i j; by_cases h : i = j
  · subst h; simp [Finset.sum_eq_zero fun k hk ↦ hzero i k (Finset.ne_of_mem_erase hk).symm]
  · simp [h, hzero i j h]

theorem graphAdmittanceMatrix_eq_diagonal_iff (y_gnd : ιI → ℂ) (y_edge : ιI → ιI → ℂ) :
    (∃ d : ιI → ℂ, graphAdmittanceMatrix y_gnd y_edge = diagonal d) ↔
      ∀ i j, i ≠ j → y_edge i j = 0 :=
  ⟨fun ⟨_, hd⟩ i j hij ↦ by simpa [hij] using congr_fun (congr_fun hd i) j,
    fun h ↦ ⟨y_gnd, graphAdmittanceMatrix_eq_diagonal y_gnd y_edge h⟩⟩

theorem isTridiagonal_iff_abs_sub_gt_one {R : Type*} [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsTridiagonal ↔ ∀ i j : Fin n, 1 < |(i : ℤ) - (j : ℤ)| → A i j = 0 := by
  rw [Matrix.isTridiagonal_iff]; refine forall₂_congr fun i j ↦ ?_
  rw [show ((i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) ↔ 1 < |(i : ℤ) - (j : ℤ)| by
    rcases lt_or_ge (i : ℤ) j with h | h <;>
      [rw [abs_of_neg (sub_neg.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> omega]

theorem graphAdmittanceMatrix_isTridiagonal_iff {n : ℕ}
    (y_gnd : Fin n → ℂ) (y_edge : Fin n → Fin n → ℂ) :
    (graphAdmittanceMatrix y_gnd y_edge).IsTridiagonal ↔
      ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → y_edge i j = 0 := by
  rw [Matrix.isTridiagonal_iff]; refine forall₂_congr fun i j ↦ forall_congr' fun hij ↦ ?_
  simp [show i ≠ j from fun h ↦ by subst h; omega]

end Graph

/-! ### 2. Table III Lossless and Reciprocal RIS Architecture Predicates -/

/-- Single-connected lossless RIS constraint on `Z_I` (Table III). -/
def IsSingleConnectedZ {ιI : Type*} [DecidableEq ιI] (Z_I : Matrix ιI ιI ℂ) : Prop :=
  ∃ x : ιI → ℝ, Z_I = Complex.I • diagonal (fun i ↦ (x i : ℂ))
theorem isSingleConnectedZ_def {ιI : Type*} [DecidableEq ιI] (Z_I : Matrix ιI ιI ℂ) :
    IsSingleConnectedZ Z_I ↔
      ∃ x : ιI → ℝ, Z_I = Complex.I • diagonal (fun i ↦ (x i : ℂ)) := by rfl

/-- Single-connected lossless RIS constraint on `Y_I` (Table III). -/
def IsSingleConnectedY {ιI : Type*} [DecidableEq ιI] (Y_I : Matrix ιI ιI ℂ) : Prop :=
  ∃ b : ιI → ℝ, Y_I = Complex.I • diagonal (fun i ↦ (b i : ℂ))
theorem isSingleConnectedY_def {ιI : Type*} [DecidableEq ιI] (Y_I : Matrix ιI ιI ℂ) :
    IsSingleConnectedY Y_I ↔
      ∃ b : ιI → ℝ, Y_I = Complex.I • diagonal (fun i ↦ (b i : ℂ)) := by rfl

/-- Single-connected lossless RIS constraint on `Θ` (Table III). -/
def IsSingleConnectedS {ιI : Type*} [DecidableEq ιI] (Θ : Matrix ιI ιI ℂ) : Prop :=
  ∃ θ : ιI → ℝ, (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
    Θ = diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
theorem isSingleConnectedS_def {ιI : Type*} [DecidableEq ιI] (Θ : Matrix ιI ιI ℂ) :
    IsSingleConnectedS Θ ↔ ∃ θ : ιI → ℝ, (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      Θ = diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) := by rfl

theorem isSingleConnectedS_iff_norm_one {ιI : Type*} [DecidableEq ιI] (Θ : Matrix ιI ιI ℂ) :
    IsSingleConnectedS Θ ↔ ∃ u : ιI → ℂ, (∀ i, ‖u i‖ = 1) ∧ Θ = diagonal u := by
  refine ⟨fun ⟨θ, _, h⟩ ↦ ⟨_, fun i ↦ by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, h⟩,
    fun ⟨u, hu, h⟩ ↦ ?_⟩
  choose θ hθ_mem hθ_exp using fun i ↦ exists_mem_Ico_exp_I_mul_eq (hu i)
  exact ⟨θ, hθ_mem, h.trans (congr_arg diagonal (funext fun i ↦ (hθ_exp i).symm))⟩

theorem isSingleConnectedS_of_exp {ιI : Type*} [DecidableEq ιI] (θ : ιI → ℝ) :
    IsSingleConnectedS (diagonal fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) :=
  (isSingleConnectedS_iff_norm_one _).mpr
    ⟨_, fun i ↦ by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (θ i), rfl⟩

/-- Fully-connected lossless reciprocal RIS constraint on `Z_I` (Table III). -/
def IsFullyConnectedZ {ιI : Type*} (Z_I : Matrix ιI ιI ℂ) : Prop :=
  ∃ X : Matrix ιI ιI ℝ, Xᵀ = X ∧ Z_I = Complex.I • X.map Complex.ofReal
theorem isFullyConnectedZ_def {ιI : Type*} (Z_I : Matrix ιI ιI ℂ) :
    IsFullyConnectedZ Z_I ↔
      ∃ X : Matrix ιI ιI ℝ, Xᵀ = X ∧ Z_I = Complex.I • X.map Complex.ofReal := by rfl

/-- Reciprocity projection (`main.tex:1143–1145`): a fully-connected lossless reciprocal RIS
impedance matrix `Z_I` is symmetric (`Z_Iᵀ = Z_I`). -/
theorem IsFullyConnectedZ.transpose_eq_self {ιI : Type*} {Z_I : Matrix ιI ιI ℂ}
    (hZ : IsFullyConnectedZ Z_I) : Z_Iᵀ = Z_I := by
  rcases hZ with ⟨X, hXT, rfl⟩
  ext i j
  simpa [Matrix.transpose_apply] using
    congr_arg (fun a : ℝ ↦ Complex.I * (a : ℂ)) (congr_fun (congr_fun hXT i) j)

/-- Fully-connected lossless reciprocal RIS constraint on `Y_I` (Table III). -/
def IsFullyConnectedY {ιI : Type*} (Y_I : Matrix ιI ιI ℂ) : Prop :=
  ∃ B : Matrix ιI ιI ℝ, Bᵀ = B ∧ Y_I = Complex.I • B.map Complex.ofReal
theorem isFullyConnectedY_def {ιI : Type*} (Y_I : Matrix ιI ιI ℂ) :
    IsFullyConnectedY Y_I ↔
      ∃ B : Matrix ιI ιI ℝ, Bᵀ = B ∧ Y_I = Complex.I • B.map Complex.ofReal := by rfl

/-- Reciprocity projection (`main.tex:1143–1145`): a fully-connected lossless reciprocal RIS
admittance matrix `Y_I` is symmetric (`Y_Iᵀ = Y_I`). -/
theorem IsFullyConnectedY.transpose_eq_self {ιI : Type*} {Y_I : Matrix ιI ιI ℂ}
    (hY : IsFullyConnectedY Y_I) : Y_Iᵀ = Y_I := by
  rcases hY with ⟨B, hBT, rfl⟩
  ext i j
  simpa [Matrix.transpose_apply] using
    congr_arg (fun a : ℝ ↦ Complex.I * (a : ℂ)) (congr_fun (congr_fun hBT i) j)

/-- Fully-connected lossless reciprocal RIS constraint on `Θ` (Table III). -/
def IsFullyConnectedS {ιI : Type*} [Fintype ιI] [DecidableEq ιI] (Θ : Matrix ιI ιI ℂ) : Prop :=
  Θ ∈ unitaryGroup ιI ℂ ∧ Θᵀ = Θ
theorem isFullyConnectedS_def {ιI : Type*} [Fintype ιI] [DecidableEq ιI] (Θ : Matrix ιI ιI ℂ) :
    IsFullyConnectedS Θ ↔ Θ ∈ unitaryGroup ιI ℂ ∧ Θᵀ = Θ := by rfl

/-- Losslessness projection (`main.tex:1143–1145`): a fully-connected lossless reciprocal RIS
scattering matrix `Θ` is unitary (`Θ ∈ unitaryGroup ιI ℂ`). -/
theorem IsFullyConnectedS.mem_unitaryGroup {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Θ : Matrix ιI ιI ℂ} (hΘ : IsFullyConnectedS Θ) : Θ ∈ unitaryGroup ιI ℂ :=
  hΘ.1

/-- Reciprocity projection (`main.tex:1143–1145`): a fully-connected lossless reciprocal RIS
scattering matrix `Θ` is symmetric (`Θᵀ = Θ`). -/
theorem IsFullyConnectedS.transpose_eq_self {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Θ : Matrix ιI ιI ℂ} (hΘ : IsFullyConnectedS Θ) : Θᵀ = Θ :=
  hΘ.2

theorem isFullyConnectedS_iff_conjTranspose_mul {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (Θ : Matrix ιI ιI ℂ) : IsFullyConnectedS Θ ↔ Θᴴ * Θ = 1 ∧ Θᵀ = Θ := by
  rw [isFullyConnectedS_def, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- Group-connected lossless reciprocal RIS constraint on `Z_I` (`G` groups of size `N_G`,
indexed on `Fin N_G × Fin G` matching `Matrix.blockDiagonal`, Table III). -/
def IsGroupConnectedZ {G N_G : ℕ} (Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) : Prop :=
  ∃ X : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
    (∀ g, (X g)ᵀ = X g) ∧ Z_I = blockDiagonal (fun g ↦ Complex.I • (X g).map Complex.ofReal)
theorem isGroupConnectedZ_def {G N_G : ℕ} (Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) :
    IsGroupConnectedZ Z_I ↔ ∃ X : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
      (∀ g, (X g)ᵀ = X g) ∧
      Z_I = blockDiagonal (fun g ↦ Complex.I • (X g).map Complex.ofReal) := by rfl

/-- Group-connected lossless reciprocal RIS constraint on `Y_I` (Table III). -/
def IsGroupConnectedY {G N_G : ℕ} (Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) : Prop :=
  ∃ B : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
    (∀ g, (B g)ᵀ = B g) ∧ Y_I = blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal)
theorem isGroupConnectedY_def {G N_G : ℕ} (Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) :
    IsGroupConnectedY Y_I ↔ ∃ B : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
      (∀ g, (B g)ᵀ = B g) ∧
      Y_I = blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal) := by rfl

/-- Group-connected lossless reciprocal RIS constraint on `Θ` (Table III). -/
def IsGroupConnectedS {G N_G : ℕ} (Θ : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) : Prop :=
  ∃ Θ_blk : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ,
    (∀ g, Θ_blk g ∈ unitaryGroup (Fin N_G) ℂ ∧ (Θ_blk g)ᵀ = Θ_blk g) ∧
    Θ = blockDiagonal Θ_blk
theorem isGroupConnectedS_def {G N_G : ℕ} (Θ : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) :
    IsGroupConnectedS Θ ↔ ∃ Θ_blk : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ,
      (∀ g, Θ_blk g ∈ unitaryGroup (Fin N_G) ℂ ∧ (Θ_blk g)ᵀ = Θ_blk g) ∧
      Θ = blockDiagonal Θ_blk := by rfl

/-- Tree-connected lossless reciprocal tridiagonal RIS constraint on `Y_I` (Table III). -/
def IsTreeConnectedY {N_I : ℕ} (Y_I : Matrix (Fin N_I) (Fin N_I) ℂ) : Prop :=
  ∃ B : Matrix (Fin N_I) (Fin N_I) ℝ,
    Bᵀ = B ∧ B.IsTridiagonal ∧ Y_I = Complex.I • B.map Complex.ofReal
theorem isTreeConnectedY_def {N_I : ℕ} (Y_I : Matrix (Fin N_I) (Fin N_I) ℂ) :
    IsTreeConnectedY Y_I ↔ ∃ B : Matrix (Fin N_I) (Fin N_I) ℝ,
      Bᵀ = B ∧ B.IsTridiagonal ∧ Y_I = Complex.I • B.map Complex.ofReal := by rfl

/-- Forest-connected lossless reciprocal block-tridiagonal RIS constraint on `Y_I` (Table III). -/
def IsForestConnectedY {G N_G : ℕ} (Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) : Prop :=
  ∃ B : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
    (∀ g, (B g)ᵀ = B g ∧ (B g).IsTridiagonal) ∧
    Y_I = blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal)
theorem isForestConnectedY_def {G N_G : ℕ} (Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) :
    IsForestConnectedY Y_I ↔ ∃ B : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ,
      (∀ g, (B g)ᵀ = B g ∧ (B g).IsTridiagonal) ∧
      Y_I = blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal) := by rfl

/-! ### Private `blockDiagonal` Helpers -/

section BlockDiagHelpers
variable {G N_G : ℕ}

private theorem blockDiagonal_I_smul_map (A : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ) :
    blockDiagonal (fun g ↦ Complex.I • (A g).map Complex.ofReal) =
      Complex.I • (blockDiagonal A).map Complex.ofReal := by
  rw [blockDiagonal_map _ Complex.ofReal Complex.ofReal_zero, ← blockDiagonal_smul]; rfl

private theorem isUnit_det_blockDiagonal_iff (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ) :
    IsUnit (blockDiagonal M).det ↔ ∀ g, IsUnit (M g).det := by
  rw [det_blockDiagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]; simp [isUnit_iff_ne_zero]

private theorem blockDiagonal_inv (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ)
    (hM : ∀ g, IsUnit (M g).det) : (blockDiagonal M)⁻¹ = blockDiagonal (fun g ↦ (M g)⁻¹) := by
  apply inv_eq_right_inv; rw [← blockDiagonal_mul]; convert blockDiagonal_one with g
  exact mul_nonsing_inv _ (hM g)

private theorem blockDiagonal_mem_unitaryGroup_iff (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ) :
    blockDiagonal M ∈ unitaryGroup (Fin N_G × Fin G) ℂ ↔ ∀ g, M g ∈ unitaryGroup (Fin N_G) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_one, blockDiagonal_inj, funext_iff]
  simp_rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; rfl

private theorem impedanceToScattering_blockDiagonal (Z₀ : ℂ)
    (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ) (hM : ∀ g, IsUnit (M g + Z₀ • 1).det) :
    impedanceToScattering Z₀ (blockDiagonal M) =
      blockDiagonal (fun g ↦ impedanceToScattering Z₀ (M g)) := by
  have h1 : (1 : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) = blockDiagonal 1 :=
    blockDiagonal_one.symm
  rw [impedanceToScattering_def, h1, ← blockDiagonal_smul, ← blockDiagonal_add,
    ← blockDiagonal_sub, blockDiagonal_inv (M + Z₀ • 1) hM, ← blockDiagonal_mul]
  congr 1; funext g; exact (impedanceToScattering_def _ _).symm

private theorem scatteringToImpedance_blockDiagonal (Z₀ : ℂ)
    (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℂ) (hM : ∀ g, IsUnit (1 - M g).det) :
    scatteringToImpedance Z₀ (blockDiagonal M) =
      blockDiagonal (fun g ↦ scatteringToImpedance Z₀ (M g)) := by
  have h1 : (1 : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ) = blockDiagonal 1 :=
    blockDiagonal_one.symm
  rw [scatteringToImpedance_def, h1, ← blockDiagonal_add, ← blockDiagonal_sub,
    blockDiagonal_inv (1 - M) hM, ← blockDiagonal_mul, ← blockDiagonal_smul]
  congr 1; funext g; exact (scatteringToImpedance_def _ _).symm

end BlockDiagHelpers

/-! ### 3. Z ↔ Y ↔ S Parameter Equivalences -/

section Equivalences

section SingleAndFully
variable {ιI : Type*} [Fintype ιI] [DecidableEq ιI]

theorem IsSingleConnectedZ.isSingleConnectedY_inv {Z_I : Matrix ιI ιI ℂ}
    (hZ_sc : IsSingleConnectedZ Z_I) (hZ_det : IsUnit Z_I.det) : IsSingleConnectedY Z_I⁻¹ := by
  rcases hZ_sc with ⟨x, rfl⟩; rw [I_smul_diagonal_ofReal] at hZ_det ⊢
  have hne : ∀ i, Complex.I * (x i : ℂ) ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp (by simpa [det_diagonal] using hZ_det.ne_zero)) i (by simp)
  rw [diagonal_inv_of_ne_zero hne]; refine ⟨fun i ↦ -(x i)⁻¹, ?_⟩
  ext i j; by_cases h : i = j <;> simp [h, Complex.inv_I, mul_comm]

theorem IsSingleConnectedY.isSingleConnectedZ_inv {Y_I : Matrix ιI ιI ℂ}
    (hY_sc : IsSingleConnectedY Y_I) (hY_det : IsUnit Y_I.det) : IsSingleConnectedZ Y_I⁻¹ :=
  IsSingleConnectedZ.isSingleConnectedY_inv hY_sc hY_det

theorem isSingleConnectedZ_iff_isSingleConnectedY_inv {Z_I : Matrix ιI ιI ℂ}
    (hZ_det : IsUnit Z_I.det) : IsSingleConnectedZ Z_I ↔ IsSingleConnectedY Z_I⁻¹ :=
  inv_pred_iff IsSingleConnectedZ (fun _ ↦ IsSingleConnectedZ.isSingleConnectedY_inv) hZ_det

theorem IsSingleConnectedZ.isUnit_det_add_smul_one {Z_I : Matrix ιI ιI ℂ}
    (hZ : IsSingleConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) : IsUnit (Z_I + (Z₀ : ℂ) • 1).det := by
  rcases hZ with ⟨x, rfl⟩
  rw [I_smul_diagonal_ofReal, ← diagonal_one (α := ℂ), ← diagonal_smul, diagonal_add]
  exact isUnit_det_diagonal fun i h ↦ by have hre := congr_arg Complex.re h; simp [hZ₀] at hre

theorem IsSingleConnectedZ.impedanceToScattering_isSingleConnectedS {Z_I : Matrix ιI ιI ℂ}
    (hZ : IsSingleConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) :
    IsSingleConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) := by
  rcases hZ with ⟨x, rfl⟩
  have hd : ∀ i, Complex.I * (x i : ℂ) + (Z₀ : ℂ) ≠ 0 := fun i h ↦ by
    have hre := congr_arg Complex.re h; simp [hZ₀] at hre
  rw [I_smul_diagonal_ofReal, impedanceToScattering_diagonal hd, isSingleConnectedS_iff_norm_one]
  exact ⟨_, fun i ↦ cayley_unit_circle_norm hZ₀, rfl⟩

theorem IsSingleConnectedS.isUnit_det_one_sub_iff {Θ : Matrix ιI ιI ℂ}
    (hΘ : IsSingleConnectedS Θ) : IsUnit (1 - Θ).det ↔ ∀ i, Θ i i ≠ 1 := by
  rcases hΘ with ⟨θ, _, rfl⟩
  rw [← diagonal_one (α := ℂ), diagonal_sub, det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simpa [sub_ne_zero] using forall_congr' fun _ ↦ ne_comm

theorem IsSingleConnectedS.scatteringToImpedance_isSingleConnectedZ {Θ : Matrix ιI ιI ℂ}
    (hΘ : IsSingleConnectedS Θ) (h1 : ∀ i, Θ i i ≠ 1) (Z₀ : ℝ) :
    IsSingleConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) := by
  rw [isSingleConnectedS_iff_norm_one] at hΘ; rcases hΘ with ⟨u, hu_norm, rfl⟩
  have hu_ne : ∀ i, 1 - u i ≠ 0 := fun i ↦ sub_ne_zero.mpr (by simpa using (h1 i).symm)
  rw [scatteringToImpedance_def, ← diagonal_one (α := ℂ), diagonal_add, diagonal_sub,
    diagonal_inv_of_ne_zero hu_ne, diagonal_mul_diagonal]
  refine ⟨fun i ↦ Z₀ * (2 * (u i).im / ‖1 - u i‖ ^ 2), ?_⟩
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, ← div_eq_mul_inv]
    rw [unit_circle_cayley_inv_purelyImaginary (hu_norm i) (by simpa using h1 i)]; push_cast; ring
  · simp [h]

theorem isSingleConnectedZ_iff_impedanceToScattering_isSingleConnectedS {Z_I : Matrix ιI ιI ℂ}
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hdet : IsUnit (Z_I + (Z₀ : ℂ) • 1).det) :
    IsSingleConnectedZ Z_I ↔ IsSingleConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) :=
  (cayley_pred_equiv IsSingleConnectedZ IsSingleConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isSingleConnectedS hZ₀) fun _ hS h1 ↦
      hS.scatteringToImpedance_isSingleConnectedZ (hS.isUnit_det_one_sub_iff.mp h1) Z₀).1 Z_I hdet

theorem isSingleConnectedS_iff_scatteringToImpedance_isSingleConnectedZ {Θ : Matrix ιI ιI ℂ}
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hdet : IsUnit (1 - Θ).det) :
    IsSingleConnectedS Θ ↔ IsSingleConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) :=
  (cayley_pred_equiv IsSingleConnectedZ IsSingleConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isSingleConnectedS hZ₀) fun _ hS h1 ↦
      hS.scatteringToImpedance_isSingleConnectedZ (hS.isUnit_det_one_sub_iff.mp h1) Z₀).2 Θ hdet

theorem IsFullyConnectedZ.isFullyConnectedY_inv {Z_I : Matrix ιI ιI ℂ}
    (hZ_fc : IsFullyConnectedZ Z_I) (hZ_det : IsUnit Z_I.det) : IsFullyConnectedY Z_I⁻¹ := by
  rcases hZ_fc with ⟨X, hXT, rfl⟩
  refine ⟨-X⁻¹, by rw [transpose_neg, transpose_nonsing_inv, hXT], ?_⟩
  rw [matrix_inv_smul_c Complex.I_ne_zero, map_ofReal_inv, Complex.inv_I, neg_smul]
  ext i j; simp [Matrix.map_apply]

theorem IsFullyConnectedY.isFullyConnectedZ_inv {Y_I : Matrix ιI ιI ℂ}
    (hY_fc : IsFullyConnectedY Y_I) (hY_det : IsUnit Y_I.det) : IsFullyConnectedZ Y_I⁻¹ :=
  IsFullyConnectedZ.isFullyConnectedY_inv hY_fc hY_det

theorem isFullyConnectedZ_iff_isFullyConnectedY_inv {Z_I : Matrix ιI ιI ℂ}
    (hZ_det : IsUnit Z_I.det) : IsFullyConnectedZ Z_I ↔ IsFullyConnectedY Z_I⁻¹ :=
  inv_pred_iff IsFullyConnectedZ (fun _ ↦ IsFullyConnectedZ.isFullyConnectedY_inv) hZ_det

theorem IsFullyConnectedZ.isUnit_det_add_smul_one {Z_I : Matrix ιI ιI ℂ}
    (hZ : IsFullyConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) : IsUnit (Z_I + (Z₀ : ℂ) • 1).det := by
  rcases hZ with ⟨X, hXT, rfl⟩
  exact isUnit_det_I_smul_add_smul_one hZ₀ (map_ofReal_isHermitian_of_symmetric X hXT)

theorem IsFullyConnectedZ.impedanceToScattering_isFullyConnectedS {Z_I : Matrix ιI ιI ℂ}
    (hZ : IsFullyConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) :
    IsFullyConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) := by
  have hdet := hZ.isUnit_det_add_smul_one hZ₀; rcases hZ with ⟨X, hXT, rfl⟩
  refine ⟨impedanceToScattering_I_smul_mem_unitaryGroup hZ₀
    (map_ofReal_isHermitian_of_symmetric X hXT), ?_⟩
  have hZT : (Complex.I • X.map Complex.ofReal)ᵀ = Complex.I • X.map Complex.ofReal := by
    ext i j; simpa [Matrix.transpose_apply] using congr_arg (fun a : ℝ ↦ Complex.I * (a : ℂ))
      (congr_fun (congr_fun hXT i) j)
  rw [impedanceToScattering_eq_mul_inv hdet, Matrix.transpose_mul, transpose_nonsing_inv]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hZT, ← impedanceToScattering_def,
    ← impedanceToScattering_eq_mul_inv hdet]

theorem IsFullyConnectedS.scatteringToImpedance_isFullyConnectedZ {Θ : Matrix ιI ιI ℂ}
    (hΘ : IsFullyConnectedS Θ) (hdet : IsUnit (1 - Θ).det) (Z₀ : ℝ) :
    IsFullyConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) := by
  rcases hΘ with ⟨hU, hT⟩
  have hU_mul : Θ * Θᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  set Z := scatteringToImpedance (Z₀ : ℂ) Θ
  have hZT : Zᵀ = Z := by
    dsimp [Z]; rw [scatteringToImpedance_def, Matrix.transpose_smul, Matrix.transpose_mul,
      transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hT,
      ← scatteringToImpedance_def, scatteringToImpedance_eq_inv_mul hdet]
  have hdetH : IsUnit (1 - Θᴴ).det := by
    rw [← conjTranspose_one, ← conjTranspose_sub, det_conjTranspose]
    exact hdet.map (starRingEnd ℂ)
  set W : Matrix ιI ιI ℂ := (1 - Θ)⁻¹ * (1 + Θ)
  have hsum : (1 - Θ) * (W + Wᴴ) * (1 - Θᴴ) = 0 := by
    have hWH_def : Wᴴ = (1 + Θᴴ) * (1 - Θᴴ)⁻¹ := by simp [W, conjTranspose_nonsing_inv]
    rw [Matrix.mul_add, Matrix.add_mul, show (1 - Θ) * W = 1 + Θ by
        dsimp [W]; rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul],
      Matrix.mul_assoc (1 - Θ) Wᴴ, show Wᴴ * (1 - Θᴴ) = 1 + Θᴴ by
        rw [hWH_def, Matrix.mul_assoc, nonsing_inv_mul _ hdetH, Matrix.mul_one]]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hU_mul]; abel
  have hWH : Wᴴ = -W := eq_neg_of_add_eq_zero_right <| by
    calc W + Wᴴ = (1 - Θ)⁻¹ * ((1 - Θ) * (W + Wᴴ) * (1 - Θᴴ)) * (1 - Θᴴ)⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv _ hdetH, Matrix.mul_one,
            ← Matrix.mul_assoc (1 - Θ)⁻¹ (1 - Θ), nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  have hZH : Zᴴ = -Z := by
    rw [show Z = (Z₀ : ℂ) • W from scatteringToImpedance_eq_inv_mul hdet,
      conjTranspose_smul, hWH, smul_neg, Complex.star_def, Complex.conj_ofReal]
  refine ⟨Matrix.of fun i j ↦ (Z i j).im, by
    ext i j; simp [show Z j i = Z i j from congr_fun (congr_fun hZT i) j], ?_⟩
  ext i j; refine Complex.ext ?_ (by simp)
  have hre := congr_arg Complex.re (congr_fun (congr_fun hZH i) j)
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
    Complex.neg_re, show Z j i = Z i j from congr_fun (congr_fun hZT i) j] at hre
  simp; linarith

theorem isFullyConnectedZ_iff_impedanceToScattering_isFullyConnectedS {Z_I : Matrix ιI ιI ℂ}
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hdet : IsUnit (Z_I + (Z₀ : ℂ) • 1).det) :
    IsFullyConnectedZ Z_I ↔ IsFullyConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) :=
  (cayley_pred_equiv IsFullyConnectedZ IsFullyConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isFullyConnectedS hZ₀)
    (fun _ hS h1 ↦ hS.scatteringToImpedance_isFullyConnectedZ h1 Z₀)).1 Z_I hdet

theorem isFullyConnectedS_iff_scatteringToImpedance_isFullyConnectedZ {Θ : Matrix ιI ιI ℂ}
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hdet : IsUnit (1 - Θ).det) :
    IsFullyConnectedS Θ ↔ IsFullyConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) :=
  (cayley_pred_equiv IsFullyConnectedZ IsFullyConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isFullyConnectedS hZ₀)
    (fun _ hS h1 ↦ hS.scatteringToImpedance_isFullyConnectedZ h1 Z₀)).2 Θ hdet

end SingleAndFully

section Group
variable {G N_G : ℕ}

theorem IsGroupConnectedZ.isGroupConnectedY_inv
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ}
    (hZ_gc : IsGroupConnectedZ Z_I) (hZ_det : IsUnit Z_I.det) : IsGroupConnectedY Z_I⁻¹ := by
  rcases hZ_gc with ⟨X, hXT, rfl⟩
  rw [isUnit_det_blockDiagonal_iff] at hZ_det; rw [blockDiagonal_inv _ hZ_det]
  choose B hBT hB_eq using fun g ↦
    IsFullyConnectedZ.isFullyConnectedY_inv ⟨X g, hXT g, rfl⟩ (hZ_det g)
  exact ⟨B, hBT, by congr 1; exact funext hB_eq⟩

theorem IsGroupConnectedY.isGroupConnectedZ_inv
    {Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ}
    (hY_gc : IsGroupConnectedY Y_I) (hY_det : IsUnit Y_I.det) : IsGroupConnectedZ Y_I⁻¹ :=
  IsGroupConnectedZ.isGroupConnectedY_inv hY_gc hY_det

theorem isGroupConnectedZ_iff_isGroupConnectedY_inv
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hZ_det : IsUnit Z_I.det) :
    IsGroupConnectedZ Z_I ↔ IsGroupConnectedY Z_I⁻¹ :=
  inv_pred_iff IsGroupConnectedZ (fun _ ↦ IsGroupConnectedZ.isGroupConnectedY_inv) hZ_det

theorem IsGroupConnectedZ.isUnit_det_add_smul_one
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ}
    (hZ : IsGroupConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) : IsUnit (Z_I + (Z₀ : ℂ) • 1).det := by
  rcases hZ with ⟨X, hXT, rfl⟩
  exact IsFullyConnectedZ.isUnit_det_add_smul_one ⟨blockDiagonal X,
    by rw [blockDiagonal_transpose]; congr 1; exact funext hXT, blockDiagonal_I_smul_map X⟩ hZ₀

theorem IsGroupConnectedZ.impedanceToScattering_isGroupConnectedS
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ}
    (hZ : IsGroupConnectedZ Z_I) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) :
    IsGroupConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) := by
  rcases hZ with ⟨X, hXT, rfl⟩
  rw [impedanceToScattering_blockDiagonal _ _ fun g ↦
    IsFullyConnectedZ.isUnit_det_add_smul_one ⟨X g, hXT g, rfl⟩ hZ₀]
  exact ⟨_, fun g ↦
    IsFullyConnectedZ.impedanceToScattering_isFullyConnectedS ⟨X g, hXT g, rfl⟩ hZ₀, rfl⟩

theorem IsGroupConnectedS.scatteringToImpedance_isGroupConnectedZ
    {Θ : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ}
    (hΘ : IsGroupConnectedS Θ) (hdet : IsUnit (1 - Θ).det) (Z₀ : ℝ) :
    IsGroupConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) := by
  rcases hΘ with ⟨Θ_blk, hblk, rfl⟩
  have h1 : (1 : Matrix (Fin N_G × Fin G) _ ℂ) = blockDiagonal 1 := blockDiagonal_one.symm
  rw [h1, ← blockDiagonal_sub, isUnit_det_blockDiagonal_iff] at hdet
  rw [scatteringToImpedance_blockDiagonal _ _ hdet]
  choose X hXT hX_eq using fun g ↦
    IsFullyConnectedS.scatteringToImpedance_isFullyConnectedZ (hblk g) (hdet g) Z₀
  exact ⟨X, hXT, by congr 1; exact funext hX_eq⟩

theorem isGroupConnectedZ_iff_impedanceToScattering_isGroupConnectedS
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    (hdet : IsUnit (Z_I + (Z₀ : ℂ) • 1).det) :
    IsGroupConnectedZ Z_I ↔ IsGroupConnectedS (impedanceToScattering (Z₀ : ℂ) Z_I) :=
  (cayley_pred_equiv IsGroupConnectedZ IsGroupConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isGroupConnectedS hZ₀)
    (fun _ hS h1 ↦ hS.scatteringToImpedance_isGroupConnectedZ h1 Z₀)).1 Z_I hdet

theorem isGroupConnectedS_iff_scatteringToImpedance_isGroupConnectedZ
    {Θ : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    (hdet : IsUnit (1 - Θ).det) :
    IsGroupConnectedS Θ ↔ IsGroupConnectedZ (scatteringToImpedance (Z₀ : ℂ) Θ) :=
  (cayley_pred_equiv IsGroupConnectedZ IsGroupConnectedS hZ₀
    (fun _ hZ ↦ hZ.impedanceToScattering_isGroupConnectedS hZ₀)
    (fun _ hS h1 ↦ hS.scatteringToImpedance_isGroupConnectedZ h1 Z₀)).2 Θ hdet

end Group

/-- Bridge identifying the multiport RIS circuit graph admittance matrix (`eq:Yij`) on `Fin N_I`
with `ElectricalNetwork.admittanceMatrix` of the complete augmented incidence matrix. -/
theorem graphAdmittanceMatrix_eq_electricalNetwork_admittanceMatrix {N_I : ℕ}
    (y_gnd : Fin N_I → ℂ) (y_edge : Fin N_I → Fin N_I → ℂ)
    (hsym : ∀ i j, y_edge i j = y_edge j i) :
    graphAdmittanceMatrix y_gnd y_edge =
      ElectricalNetwork.admittanceMatrix (ElectricalNetwork.completeAugmentedIncidence N_I)
        (Sum.elim (fun e : ElectricalNetwork.OrderedPair N_I ↦ y_edge e.1.1 e.1.2) y_gnd) := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [graphAdmittanceMatrix_apply_diag,
      ElectricalNetwork.admittanceMatrix_complete_apply_self_of_symm y_edge hsym y_gnd i]
  · rw [graphAdmittanceMatrix_apply_ne _ _ h,
      ElectricalNetwork.admittanceMatrix_complete_apply_ne_of_symm y_edge hsym y_gnd h]

private theorem graphAdmittanceMatrix_eq_blockDiagonal {G N_G : ℕ}
    {y_gnd : Fin N_G × Fin G → ℂ} {y_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℂ}
    (b_gnd : Fin N_G × Fin G → ℝ) (b_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℝ)
    (hgnd : ∀ p, y_gnd p = Complex.I * (b_gnd p : ℂ))
    (hedge : ∀ p q, y_edge p q = Complex.I * (b_edge p q : ℂ))
    (hblk : ∀ (i j : Fin N_G) (g g' : Fin G), g ≠ g' → b_edge (i, g) (j, g') = 0) :
    graphAdmittanceMatrix y_gnd y_edge = blockDiagonal (fun g ↦ Complex.I •
      (graphSusceptanceMatrix (fun i ↦ b_gnd (i, g)) (fun i j ↦ b_edge (i, g) (j, g))).map
        Complex.ofReal) := by
  ext ⟨i, g⟩ ⟨j, g'⟩
  by_cases hg : g = g'
  · subst hg
    by_cases hij : i = j
    · subst hij
      have hsum : ∑ k ∈ Finset.univ.erase (i, g), b_edge (i, g) k =
          ∑ k ∈ Finset.univ.erase i, b_edge (i, g) (k, g) := by
        have htot1 : b_edge (i, g) (i, g) + ∑ k ∈ Finset.univ.erase (i, g), b_edge (i, g) k =
            ∑ k : Fin N_G × Fin G, b_edge (i, g) k :=
          Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i, g))
        have htot2 : ∑ k : Fin N_G × Fin G, b_edge (i, g) k =
            b_edge (i, g) (i, g) + ∑ k ∈ Finset.univ.erase i, b_edge (i, g) (k, g) := by
          rw [Fintype.sum_prod_type]
          have hinner : ∀ k : Fin N_G,
              ∑ q : Fin G, b_edge (i, g) (k, q) = b_edge (i, g) (k, g) := fun k ↦
            Finset.sum_eq_single g (fun q _ hqg ↦ hblk i k g q hqg.symm)
              (fun h ↦ absurd (Finset.mem_univ g) h)
          simp_rw [hinner]
          exact (Finset.add_sum_erase Finset.univ (fun k ↦ b_edge (i, g) (k, g))
            (Finset.mem_univ i)).symm
        exact add_left_cancel (htot1.trans htot2)
      simp only [graphAdmittanceMatrix_apply_diag, hgnd, hedge, blockDiagonal_apply_eq,
        Matrix.smul_apply, Matrix.map_apply, graphSusceptanceMatrix_apply_diag, smul_eq_mul]
      rw [← Finset.mul_sum, ← mul_add, ← Complex.ofReal_sum, hsum, ← Complex.ofReal_add]
    · have hne : (i, g) ≠ (j, g) := fun h ↦ hij (congr_arg Prod.fst h)
      simp [hne, hedge, hij]
  · have hne : (i, g) ≠ (j, g') := fun h ↦ hg (congr_arg Prod.snd h)
    simp [hne, hedge, hblk i j g g' hg, blockDiagonal_apply_ne _ _ _ hg]

/-- Circuit graph admittance matrix (`eq:Yij`) realization for single-connected RIS
(Table III). -/
theorem graphAdmittanceMatrix_isSingleConnectedY {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {y_gnd : ιI → ℂ} {y_edge : ιI → ιI → ℂ} (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ)
    (hgnd : ∀ i, y_gnd i = Complex.I * (b_gnd i : ℂ))
    (hedge : ∀ i j, y_edge i j = Complex.I * (b_edge i j : ℂ))
    (hzero : ∀ i j, i ≠ j → b_edge i j = 0) :
    IsSingleConnectedY (graphAdmittanceMatrix y_gnd y_edge) := by
  rw [graphAdmittanceMatrix_eq_diagonal y_gnd y_edge fun i j hij ↦ by
    rw [hedge i j, hzero i j hij, Complex.ofReal_zero, mul_zero]]
  exact ⟨b_gnd, by ext i j; by_cases h : i = j <;> simp [h, hgnd]⟩

/-- Circuit graph admittance matrix (`eq:Yij`) realization for fully-connected BD-RIS
(Table III). -/
theorem graphAdmittanceMatrix_isFullyConnectedY {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {y_gnd : ιI → ℂ} {y_edge : ιI → ιI → ℂ} (b_gnd : ιI → ℝ) (b_edge : ιI → ιI → ℝ)
    (hgnd : ∀ i, y_gnd i = Complex.I * (b_gnd i : ℂ))
    (hedge : ∀ i j, y_edge i j = Complex.I * (b_edge i j : ℂ))
    (hsym : ∀ i j, b_edge i j = b_edge j i) :
    IsFullyConnectedY (graphAdmittanceMatrix y_gnd y_edge) :=
  ⟨graphSusceptanceMatrix b_gnd b_edge, graphSusceptanceMatrix_transpose_eq b_gnd b_edge hsym,
    graphAdmittanceMatrix_purelyImaginary b_gnd b_edge hgnd hedge⟩

/-- Circuit graph admittance matrix (`eq:Yij`) realization for group-connected BD-RIS
(Table III). -/
theorem graphAdmittanceMatrix_isGroupConnectedY {G N_G : ℕ}
    {y_gnd : Fin N_G × Fin G → ℂ} {y_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℂ}
    (b_gnd : Fin N_G × Fin G → ℝ) (b_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℝ)
    (hgnd : ∀ p, y_gnd p = Complex.I * (b_gnd p : ℂ))
    (hedge : ∀ p q, y_edge p q = Complex.I * (b_edge p q : ℂ))
    (hsym : ∀ p q, b_edge p q = b_edge q p)
    (hblk : ∀ (i j : Fin N_G) (g g' : Fin G), g ≠ g' → b_edge (i, g) (j, g') = 0) :
    IsGroupConnectedY (graphAdmittanceMatrix y_gnd y_edge) :=
  ⟨fun g ↦ graphSusceptanceMatrix (fun i ↦ b_gnd (i, g)) (fun i j ↦ b_edge (i, g) (j, g)),
    fun g ↦ graphSusceptanceMatrix_transpose_eq _ _ (fun i j ↦ hsym (i, g) (j, g)),
    graphAdmittanceMatrix_eq_blockDiagonal b_gnd b_edge hgnd hedge hblk⟩

/-- Circuit graph admittance matrix (`eq:Yij`) realization for tree-connected BD-RIS
(Table III). -/
theorem graphAdmittanceMatrix_isTreeConnectedY {N_I : ℕ}
    {y_gnd : Fin N_I → ℂ} {y_edge : Fin N_I → Fin N_I → ℂ}
    (b_gnd : Fin N_I → ℝ) (b_edge : Fin N_I → Fin N_I → ℝ)
    (hgnd : ∀ i, y_gnd i = Complex.I * (b_gnd i : ℂ))
    (hedge : ∀ i j, y_edge i j = Complex.I * (b_edge i j : ℂ))
    (hsym : ∀ i j, b_edge i j = b_edge j i)
    (htri : ∀ i j : Fin N_I, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → b_edge i j = 0) :
    IsTreeConnectedY (graphAdmittanceMatrix y_gnd y_edge) :=
  ⟨graphSusceptanceMatrix b_gnd b_edge, graphSusceptanceMatrix_transpose_eq b_gnd b_edge hsym,
    Matrix.isTridiagonal_iff.mpr fun i j hij ↦ by
      simp [show i ≠ j from fun h ↦ by subst h; omega, htri i j hij],
    graphAdmittanceMatrix_purelyImaginary b_gnd b_edge hgnd hedge⟩

/-- Circuit graph admittance matrix (`eq:Yij`) realization for forest-connected BD-RIS
(Table III). -/
theorem graphAdmittanceMatrix_isForestConnectedY {G N_G : ℕ}
    {y_gnd : Fin N_G × Fin G → ℂ} {y_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℂ}
    (b_gnd : Fin N_G × Fin G → ℝ) (b_edge : (Fin N_G × Fin G) → (Fin N_G × Fin G) → ℝ)
    (hgnd : ∀ p, y_gnd p = Complex.I * (b_gnd p : ℂ))
    (hedge : ∀ p q, y_edge p q = Complex.I * (b_edge p q : ℂ))
    (hsym : ∀ p q, b_edge p q = b_edge q p)
    (hblk : ∀ (i j : Fin N_G) (g g' : Fin G), g ≠ g' → b_edge (i, g) (j, g') = 0)
    (htri : ∀ (g : Fin G) (i j : Fin N_G),
      (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → b_edge (i, g) (j, g) = 0) :
    IsForestConnectedY (graphAdmittanceMatrix y_gnd y_edge) :=
  ⟨fun g ↦ graphSusceptanceMatrix (fun i ↦ b_gnd (i, g)) (fun i j ↦ b_edge (i, g) (j, g)),
    fun g ↦ ⟨graphSusceptanceMatrix_transpose_eq _ _ (fun i j ↦ hsym (i, g) (j, g)),
      Matrix.isTridiagonal_iff.mpr fun i j hij ↦ by
        simp [show i ≠ j from fun h ↦ by subst h; omega, htri g i j hij]⟩,
    graphAdmittanceMatrix_eq_blockDiagonal b_gnd b_edge hgnd hedge hblk⟩

end Equivalences

/-! ### 4. Architecture Hierarchy Inclusions -/

section Hierarchy
variable {G N_G : ℕ}

/-- Single-connected `Z` is group-connected with group size `N_G = 1`. -/
theorem IsSingleConnectedZ.isGroupConnectedZ
    {Z_I : Matrix (Fin 1 × Fin G) (Fin 1 × Fin G) ℂ} (hZ : IsSingleConnectedZ Z_I) :
    IsGroupConnectedZ Z_I := by
  rcases hZ with ⟨x, rfl⟩
  refine ⟨fun g ↦ diagonal (fun i ↦ x (i, g)), fun g ↦ diagonal_transpose _, ?_⟩
  ext ⟨i, g⟩ ⟨j, g'⟩; by_cases hg : g = g'
  · subst hg; by_cases hij : i = j <;> simp [hij]
  · simp [blockDiagonal_apply_ne _ _ _ hg, hg]

/-- Single-connected `Y` is group-connected with group size `N_G = 1`. -/
theorem IsSingleConnectedY.isGroupConnectedY
    {Y_I : Matrix (Fin 1 × Fin G) (Fin 1 × Fin G) ℂ} (hY : IsSingleConnectedY Y_I) :
    IsGroupConnectedY Y_I := IsSingleConnectedZ.isGroupConnectedZ hY

/-- Single-connected `S` is group-connected with group size `N_G = 1`. -/
theorem IsSingleConnectedS.isGroupConnectedS
    {Θ : Matrix (Fin 1 × Fin G) (Fin 1 × Fin G) ℂ} (hΘ : IsSingleConnectedS Θ) :
    IsGroupConnectedS Θ := by
  rcases hΘ with ⟨θ, _, rfl⟩
  refine ⟨fun g ↦ diagonal (fun i ↦ Complex.exp (Complex.I * (θ (i, g) : ℂ))), fun g ↦ ⟨?_,
    diagonal_transpose _⟩, by rw [blockDiagonal_diagonal]⟩
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
  simp [Matrix.mul_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- Every single-connected `Y` matrix is tree-connected. -/
theorem IsSingleConnectedY.isTreeConnectedY {N_I : ℕ} {Y_I : Matrix (Fin N_I) (Fin N_I) ℂ}
    (hY : IsSingleConnectedY Y_I) : IsTreeConnectedY Y_I := by
  rcases hY with ⟨b, rfl⟩
  refine ⟨diagonal b, diagonal_transpose b, Matrix.isTridiagonal_diagonal b, ?_⟩
  ext i j; by_cases h : i = j <;> simp [h]

/-- Every tree-connected `Y` matrix reindexes to a 1-group forest-connected `Y` matrix. -/
theorem IsTreeConnectedY.isForestConnectedY_reindex {N_I : ℕ} {Y_I : Matrix (Fin N_I) (Fin N_I) ℂ}
    (hY : IsTreeConnectedY Y_I) :
    IsForestConnectedY (Y_I.reindex (Equiv.prodUnique (Fin N_I) (Fin 1)).symm
      (Equiv.prodUnique (Fin N_I) (Fin 1)).symm) := by
  rcases hY with ⟨B, hBT, hB_tri, rfl⟩
  exact ⟨fun _ ↦ B, fun _ ↦ ⟨hBT, hB_tri⟩, by
    ext ⟨i, g⟩ ⟨j, g'⟩; obtain rfl := Subsingleton.elim g g'; simp [Equiv.prodUnique]⟩

theorem isTreeConnectedY_iff_isForestConnectedY_one {N_I : ℕ}
    (Y_I : Matrix (Fin N_I) (Fin N_I) ℂ) :
    IsTreeConnectedY Y_I ↔ IsForestConnectedY (Y_I.reindex
      (Equiv.prodUnique (Fin N_I) (Fin 1)).symm (Equiv.prodUnique (Fin N_I) (Fin 1)).symm) :=
  ⟨fun h ↦ h.isForestConnectedY_reindex, fun ⟨B, hB, hY⟩ ↦ ⟨B 0, (hB 0).1, (hB 0).2, by
    ext i j
    simpa [Equiv.prodUnique] using congr_fun (congr_fun hY (i, (0 : Fin 1))) (j, (0 : Fin 1))⟩⟩

/-- Every forest-connected `Y` matrix is group-connected. -/
theorem IsForestConnectedY.isGroupConnectedY
    {Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hY : IsForestConnectedY Y_I) :
    IsGroupConnectedY Y_I := by rcases hY with ⟨B, hB, rfl⟩; exact ⟨B, fun g ↦ (hB g).1, rfl⟩

/-- Every group-connected `Z` matrix is fully-connected. -/
theorem IsGroupConnectedZ.isFullyConnectedZ
    {Z_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hZ : IsGroupConnectedZ Z_I) :
    IsFullyConnectedZ Z_I := by
  rcases hZ with ⟨X, hXT, rfl⟩
  exact ⟨blockDiagonal X, by rw [blockDiagonal_transpose]; congr 1; exact funext hXT,
    blockDiagonal_I_smul_map X⟩

/-- Every group-connected `Y` matrix is fully-connected. -/
theorem IsGroupConnectedY.isFullyConnectedY
    {Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hY : IsGroupConnectedY Y_I) :
    IsFullyConnectedY Y_I := IsGroupConnectedZ.isFullyConnectedZ hY

/-- Every group-connected `S` matrix is fully-connected. -/
theorem IsGroupConnectedS.isFullyConnectedS
    {Θ : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hΘ : IsGroupConnectedS Θ) :
    IsFullyConnectedS Θ := by
  rcases hΘ with ⟨Θ_blk, hblk, rfl⟩
  refine ⟨(blockDiagonal_mem_unitaryGroup_iff Θ_blk).mpr fun g ↦ (hblk g).1, ?_⟩
  rw [blockDiagonal_transpose]; congr 1; exact funext fun g ↦ (hblk g).2

/-- Every single-connected `Z` matrix is fully-connected. -/
theorem IsSingleConnectedZ.isFullyConnectedZ {ιI : Type*} [DecidableEq ιI]
    {Z_I : Matrix ιI ιI ℂ} (hZ : IsSingleConnectedZ Z_I) : IsFullyConnectedZ Z_I := by
  rcases hZ with ⟨x, rfl⟩
  exact ⟨diagonal x, diagonal_transpose x, by ext i j; by_cases h : i = j <;> simp [h]⟩

/-- Every single-connected `Y` matrix is fully-connected. -/
theorem IsSingleConnectedY.isFullyConnectedY {ιI : Type*} [DecidableEq ιI]
    {Y_I : Matrix ιI ιI ℂ} (hY : IsSingleConnectedY Y_I) : IsFullyConnectedY Y_I :=
  IsSingleConnectedZ.isFullyConnectedZ hY

/-- Every single-connected `S` matrix is fully-connected. -/
theorem IsSingleConnectedS.isFullyConnectedS {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Θ : Matrix ιI ιI ℂ} (hΘ : IsSingleConnectedS Θ) : IsFullyConnectedS Θ := by
  rw [isSingleConnectedS_iff_norm_one] at hΘ; rcases hΘ with ⟨u, hu, rfl⟩
  refine ⟨?_, diagonal_transpose u⟩
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq]
    rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [diagonal_apply_ne _ hk.symm]),
      diagonal_apply_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i]
    norm_num
  · simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i = k
    · subst hk; simp [Ne.symm h]
    · simp [hk]

/-- Every tree-connected `Y` matrix is fully-connected. -/
theorem IsTreeConnectedY.isFullyConnectedY {N_I : ℕ} {Y_I : Matrix (Fin N_I) (Fin N_I) ℂ}
    (hY : IsTreeConnectedY Y_I) : IsFullyConnectedY Y_I := by
  rcases hY with ⟨B, hBT, _, hY⟩; exact ⟨B, hBT, hY⟩

/-- Every forest-connected `Y` matrix is fully-connected. -/
theorem IsForestConnectedY.isFullyConnectedY
    {Y_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hY : IsForestConnectedY Y_I) :
    IsFullyConnectedY Y_I := hY.isGroupConnectedY.isFullyConnectedY

end Hierarchy

/-! ### 5. Footnote `^\star` Tridiagonal Counterexample and Group-Size Formula -/

section Counterexamples

/-- Real tridiagonal symmetric susceptance matrix `B_I` on `Fin 3` (footnote `^\star`). -/
def tridiagonalAdmittanceB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => 1
    | _, _ => 0
theorem tridiagonalAdmittanceB_def :
    tridiagonalAdmittanceB = Matrix.of (fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => 1
      | _, _ => 0) := by rfl

/-- Lossless reciprocal tree-connected admittance matrix `Y_I = j B_I` on `Fin 3`. -/
def tridiagonalAdmittanceY : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • tridiagonalAdmittanceB.map Complex.ofReal
theorem tridiagonalAdmittanceY_def :
    tridiagonalAdmittanceY = Complex.I • tridiagonalAdmittanceB.map Complex.ofReal := by rfl

/-- `tridiagonalAdmittanceY` satisfies the tree-connected BD-RIS constraint. -/
theorem tridiagonalAdmittanceY_isTreeConnectedY : IsTreeConnectedY tridiagonalAdmittanceY :=
  ⟨tridiagonalAdmittanceB,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [tridiagonalAdmittanceB],
    Matrix.isTridiagonal_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [tridiagonalAdmittanceB],
    tridiagonalAdmittanceY_def⟩

/-- `tridiagonalAdmittanceY` is not single-connected. -/
theorem tridiagonalAdmittanceY_not_isSingleConnectedY :
    ¬ IsSingleConnectedY tridiagonalAdmittanceY := by
  rintro ⟨b, hb⟩; have h01 := congr_fun (congr_fun hb 0) 1
  simp [tridiagonalAdmittanceY, tridiagonalAdmittanceB] at h01

private def tridiagonalAdmittanceYInv : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • (Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => -1
    | 0, 2 | 1, 1 | 2, 0 => 1
    | _, _ => (0 : ℂ))

private theorem tridiagonalAdmittanceY_mul_inv_witness :
    tridiagonalAdmittanceY * tridiagonalAdmittanceYInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tridiagonalAdmittanceY, tridiagonalAdmittanceB,
    tridiagonalAdmittanceYInv, Matrix.mul_apply, Fin.sum_univ_three]

/-- `tridiagonalAdmittanceY` has invertible determinant. -/
theorem tridiagonalAdmittanceY_isUnit_det : IsUnit tridiagonalAdmittanceY.det :=
  isUnit_det_of_right_inverse tridiagonalAdmittanceY_mul_inv_witness

/-- Entry `(0, 2)` of `tridiagonalAdmittanceY⁻¹` equals `j`. -/
theorem tridiagonalAdmittanceY_inv_apply_zero_two : tridiagonalAdmittanceY⁻¹ 0 2 = Complex.I := by
  rw [inv_eq_right_inv tridiagonalAdmittanceY_mul_inv_witness]; simp [tridiagonalAdmittanceYInv]

/-- The inverse impedance matrix `tridiagonalAdmittanceY⁻¹` is not tridiagonal. -/
theorem tridiagonalAdmittanceY_inv_not_isTridiagonal :
    ¬ tridiagonalAdmittanceY⁻¹.IsTridiagonal := by
  intro htri; have h02 := Matrix.isTridiagonal_iff.mp htri 0 2 (Or.inl (by decide))
  rw [tridiagonalAdmittanceY_inv_apply_zero_two] at h02; exact Complex.I_ne_zero h02

private def tridiagonalAdmittanceYAddOneInv : Matrix (Fin 3) (Fin 3) ℂ :=
  (4 * Complex.I)⁻¹ • Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 | 2, 2 => 1 + 2 * Complex.I
    | 1, 1 => 2 * Complex.I
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1 - Complex.I
    | 0, 2 | 2, 0 => -1
    | _, _ => 0

private theorem tridiagonalAdmittanceY_add_one_mul_inv_witness :
    (tridiagonalAdmittanceY + (1 : ℂ) • 1) * tridiagonalAdmittanceYAddOneInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tridiagonalAdmittanceY, tridiagonalAdmittanceB,
    tridiagonalAdmittanceYAddOneInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq]

/-- `tridiagonalAdmittanceY + 1` has invertible determinant. -/
theorem tridiagonalAdmittanceY_isUnit_det_add_one :
    IsUnit (tridiagonalAdmittanceY + (1 : ℂ) • 1).det :=
  isUnit_det_of_right_inverse tridiagonalAdmittanceY_add_one_mul_inv_witness

/-- `tridiagonalAdmittanceY⁻¹ + 1` has invertible determinant. -/
theorem tridiagonalAdmittanceY_inv_isUnit_det_add_one :
    IsUnit (tridiagonalAdmittanceY⁻¹ + (1 : ℂ) • 1).det := by
  simpa using isUnit_det_inv_add_inv_smul_one one_ne_zero tridiagonalAdmittanceY_isUnit_det
    tridiagonalAdmittanceY_isUnit_det_add_one

/-- Entry `(0, 2)` of `impedanceToScattering 1 tridiagonalAdmittanceY⁻¹` equals `j / 2`. -/
theorem tridiagonalAdmittanceY_scattering_apply_zero_two :
    impedanceToScattering 1 tridiagonalAdmittanceY⁻¹ 0 2 = Complex.I / 2 := by
  rw [← inv_one (G := ℂ), impedanceToScattering_inv one_ne_zero
    tridiagonalAdmittanceY_isUnit_det tridiagonalAdmittanceY_isUnit_det_add_one, Matrix.neg_apply]
  have hsub := congr_fun (congr_fun (one_sub_impedanceToScattering
    tridiagonalAdmittanceY_isUnit_det_add_one) 0) 2
  simp only [Matrix.sub_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_sub,
    Matrix.smul_apply, smul_eq_mul, mul_one,
    inv_eq_right_inv tridiagonalAdmittanceY_add_one_mul_inv_witness] at hsub
  rw [hsub]
  simp only [tridiagonalAdmittanceYAddOneInv, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  field_simp; ring_nf; simp [Complex.I_sq]

/-- The scattering matrix `impedanceToScattering 1 tridiagonalAdmittanceY⁻¹` is not tridiagonal. -/
theorem tridiagonalAdmittanceY_scattering_not_isTridiagonal :
    ¬ (impedanceToScattering 1 tridiagonalAdmittanceY⁻¹).IsTridiagonal := by
  intro htri; have h02 := Matrix.isTridiagonal_iff.mp htri 0 2 (Or.inl (by decide))
  rw [tridiagonalAdmittanceY_scattering_apply_zero_two] at h02
  exact Complex.I_ne_zero (by linear_combination 2 * h02)

/-- Footnote `^\star` counterexample (`main.tex:1123`, `arXiv:2311.10561v2`): a lossless
reciprocal tree-connected admittance matrix `Y_I` on `Fin 3` (`IsTreeConnectedY Y_I`) whose
impedance matrix `Y_I⁻¹` and unit-reference scattering matrix `impedanceToScattering 1 Y_I⁻¹` are
both non-tridiagonal. -/
theorem tridiagonal_footnote_counterexample :
    ∃ Y_I : Matrix (Fin 3) (Fin 3) ℂ,
      IsTreeConnectedY Y_I ∧ IsUnit Y_I.det ∧ IsUnit (Y_I⁻¹ + (1 : ℂ) • 1).det ∧
      ¬ Y_I⁻¹.IsTridiagonal ∧ ¬ (impedanceToScattering 1 Y_I⁻¹).IsTridiagonal :=
  ⟨tridiagonalAdmittanceY, tridiagonalAdmittanceY_isTreeConnectedY,
    tridiagonalAdmittanceY_isUnit_det, tridiagonalAdmittanceY_inv_isUnit_det_add_one,
    tridiagonalAdmittanceY_inv_not_isTridiagonal,
    tridiagonalAdmittanceY_scattering_not_isTridiagonal⟩

/-- Concrete witness for the `N_G = N / G` discrepancy (`main.tex:1142` vs `main.tex:174`,
`arXiv:2311.10561v2`): for `N_T = 1`, `N_I = 2`, `N_R = 1`, `G = 1`, all divisibility and
positivity hypotheses hold jointly, yet `(N_T + N_I + N_R) / G = 4 ≠ 2 = N_I / G`. -/
theorem groupSize_erratum_witness :
    0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧
    (1 : ℕ) ∣ 2 ∧ (1 : ℕ) ∣ (1 + 2 + 1) ∧
    (1 + 2 + 1) / 1 = 4 ∧ (2 : ℕ) / 1 = 2 ∧ (1 + 2 + 1) / 1 ≠ (2 : ℕ) / 1 := by decide

/-- Refutation of the group-size formula `N_G = N / G` at `main.tex:1142` (where
`N = N_T + N_I + N_R` at `main.tex:174`, `arXiv:2311.10561v2`) under all positivity and
divisibility assumptions. -/
theorem groupSize_erratum_counterexample :
    ¬ (∀ N_T N_I N_R G : ℕ, 0 < N_T → 0 < N_I → 0 < N_R → 0 < G →
      G ∣ N_I → G ∣ (N_T + N_I + N_R) → (N_T + N_I + N_R) / G = N_I / G) := fun h ↦
  (by decide : (1 + 2 + 1 : ℕ) / 1 ≠ 2 / 1)
    (h 1 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Correct RIS group size identity: partitioning `N_I` RIS ports into `G > 0` equal groups of
size `N_G` gives `N_G = N_I / G`. -/
theorem groupSize_eq_div {G N_G N_I : ℕ} (hG : 0 < G) (hNI : G * N_G = N_I) : N_G = N_I / G := by
  rw [← hNI, Nat.mul_div_right _ hG]

end Counterexamples

end Papers.arxiv_2311_10561
