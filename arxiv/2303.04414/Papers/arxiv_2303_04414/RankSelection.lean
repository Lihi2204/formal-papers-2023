/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malong Ke, Zhen Gao, Mingyu Zhou, Dezhi
   Zheng, Derrick Wing Kwan Ng, H. Vincent Poor, "Next-Generation URLLC with Massive Devices: A
   Unified Semi-Blind Detection Framework for Sourced and Unsourced Random Access",
   arXiv:2303.04414 (v1), https://arxiv.org/abs/2303.04414. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2303_04414.SystemModel
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.WeylSingularValue
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# SVD-Based Rank Selection and Noiseless Signal Rank

Formalization of Section V-A ("SVD-Based Rank Selection") of arXiv:2303.04414v1 under standard
Lean axioms: the rank bounds and exact rank `K_a` of the noiseless received signal
`Z = H_act X_act` (Proposition 1), an explicit counterexample showing linear independence cannot
be omitted even for distinct BPSK active rows with a common pilot column, the complex rectangular
SVD and orthogonal signal/noise subspace splitting, vanishing of the noise subspace when
`rank(Y) ≤ K_a`, Weyl's singular value perturbation bound, and high-SNR recovery of `K_a` via
the adjacent singular value ratio estimator (`Eq_rankSel`).

## Main declarations

* Noiseless rank: `noiselessRank_le_min`, `noiselessRank_ge_sylvester`,
  `rank_eq_of_linearIndependent_cols`, `rank_eq_of_linearIndependent_rows`,
  `prop_rank_noiseless_signal`, `prop_rank_noiseless_angular_mra`,
  `nonvacuity_prop_rank_noiseless_angular_mra`, `sharpness_rank_without_linear_independence`.
* Complex SVD & subspaces: `sigmaRectMatrix`, `exists_complex_svd`, `signalSingularMask`,
  `noiseSingularMask`, `signalSubspace`, `noiseSubspace`, `svd_subspace_split`,
  `signalSubspace_conjTranspose_mul_noiseSubspace`,
  `signalSubspace_mul_conjTranspose_noiseSubspace`, `frobenius_norm_sq_svd_split`,
  `noiseSubspace_eq_zero_of_rank_le`.
* Ratio rank estimator & Weyl perturbation: `singularValueRatio`, `singularValue_pos_of_lt_rank`,
  `singularValueRatio_pos_of_succ_lt_rank`, `singularValues_add_sub_le`, `svdRankEstimate`,
  `svdRankEstimate_eq_of_high_snr`, `nonvacuity_svdRankEstimate_eq_of_high_snr`.

## Source correspondence

Proposition 1, `InEq_rank1`, `InEq_rank2`, `Eq_rankSel`, and the SVD subspace decomposition in
Section V-A (`SubSec_rankSel`) of `manuscript.tex` (`arXiv:2303.04414v1`). Source discrepancies:
none
(Remark 3 notes the heuristic argmax `Eq_rankSel` requires a strict spectral gap at finite SNR).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04414

/-! ### Proposition 1: Rank of the Noiseless Received Signal -/

/-- Upper rank bound `rank(H_act * X_act) ≤ min (rank H_act) (rank X_act)` (`InEq_rank1`). -/
theorem noiselessRank_le_min {N Ka L : ℕ}
    (H_act : Matrix (Fin N) (Fin Ka) ℂ) (X_act : Matrix (Fin Ka) (Fin L) ℂ) :
    (H_act * X_act).rank ≤ min H_act.rank X_act.rank :=
  Matrix.rank_mul_le H_act X_act

/-- Sylvester lower rank inequality `rank H_act + rank X_act ≤ rank(H_act * X_act) + K_a`
(`InEq_rank2`). -/
theorem noiselessRank_ge_sylvester {N Ka L : ℕ}
    (H_act : Matrix (Fin N) (Fin Ka) ℂ) (X_act : Matrix (Fin Ka) (Fin L) ℂ) :
    H_act.rank + X_act.rank ≤ (H_act * X_act).rank + Ka := by
  simpa [Fintype.card_fin] using Matrix.rank_mul_ge H_act X_act

/-- An `N × K_a` matrix with linearly independent columns has rank `K_a`. -/
theorem rank_eq_of_linearIndependent_cols {N Ka : ℕ}
    {H_act : Matrix (Fin N) (Fin Ka) ℂ} (hH : LinearIndependent ℂ H_act.col) :
    H_act.rank = Ka := by
  have hrow : LinearIndependent ℂ H_actᵀ.row := by
    simpa only [Matrix.row_transpose] using hH
  rw [← Matrix.rank_transpose H_act, hrow.rank_matrix, Fintype.card_fin]

/-- A `K_a × L` matrix with linearly independent rows has rank `K_a`. -/
theorem rank_eq_of_linearIndependent_rows {Ka L : ℕ}
    {X_act : Matrix (Fin Ka) (Fin L) ℂ} (hX : LinearIndependent ℂ X_act.row) :
    X_act.rank = Ka := by
  rw [hX.rank_matrix, Fintype.card_fin]

/-- Rank of the noiseless received signal (`SubSec_rankSel`): when `K_a < N`, `K_a < L`,
`H_act` has linearly independent columns, and `X_act` has linearly independent rows, the product
`Z = H_act * X_act` has exact rank `K_a`. -/
theorem prop_rank_noiseless_signal {N Ka L : ℕ}
    (H_act : Matrix (Fin N) (Fin Ka) ℂ) (X_act : Matrix (Fin Ka) (Fin L) ℂ)
    (hN : Ka < N) (hL : Ka < L)
    (hH : LinearIndependent ℂ H_act.col) (hX : LinearIndependent ℂ X_act.row) :
    (H_act * X_act).rank = Ka := by
  have hH_le : H_act.rank ≤ Ka := by
    simpa only [min_eq_right hN.le] using le_min H_act.rank_le_height H_act.rank_le_width
  have hX_le : X_act.rank ≤ Ka := by
    simpa only [min_eq_left hL.le] using le_min X_act.rank_le_height X_act.rank_le_width
  have hle : (H_act * X_act).rank ≤ Ka := by
    refine (noiselessRank_le_min H_act X_act).trans ?_
    simpa only [min_self] using min_le_min hH_le hX_le
  have hge : Ka ≤ (H_act * X_act).rank := by
    have hsyl := noiselessRank_ge_sylvester H_act X_act
    rw [rank_eq_of_linearIndependent_cols hH, rank_eq_of_linearIndependent_rows hX] at hsyl
    omega
  exact le_antisymm hle hge

/-- Rank of the noiseless angular-domain MRA frame signal `A_R (G X)` from `SystemModel` via
active-submatrix reduction (`Eq_rxAngAct`, `SubSec_rankSel`). -/
theorem prop_rank_noiseless_angular_mra {N K Ka L : ℕ} [NeZero N]
    (A : Finset (Fin K)) (e : Fin Ka ≃ A)
    (g : Fin K → Fin N → ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    (hN : Ka < N) (hL : Ka < L)
    (hH : LinearIndependent ℂ
      (activeSubCols (dftMatrix N * mraChannelMatrix A g) e).col)
    (hX : LinearIndependent ℂ (activeSubRows X e).row) :
    (dftMatrix N * rxFrameSignal (mraChannelMatrix A g) X 0).rank = Ka := by
  rw [angular_rxFrameSignal_eq, Matrix.mul_zero, add_zero]
  have hsupp : ∀ k ∉ A, ∀ n, (dftMatrix N * mraChannelMatrix A g) n k = 0 := by
    intro k hk n
    simp [Matrix.mul_apply, hk]
  rw [mul_eq_activeSubCols_mul_activeSubRows (dftMatrix N * mraChannelMatrix A g) X e hsupp]
  exact prop_rank_noiseless_signal _ _ hN hL hH hX

/-- Joint non-vacuity witness for `prop_rank_noiseless_angular_mra` (`N = 4 > K_a = 2`,
`L = 4 > K_a = 2`, `K = 4`) with `A = {0, 1}`, orthogonal angular-domain DFT channel columns,
and BPSK active signals carrying constant scalar pilot `1` in column `0`. -/
theorem nonvacuity_prop_rank_noiseless_angular_mra :
    ∃ (A : Finset (Fin 4)) (e : Fin 2 ≃ A)
      (g : Fin 4 → Fin 4 → ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ),
      A.card = 2 ∧
      LinearIndependent ℂ (activeSubCols (dftMatrix 4 * mraChannelMatrix A g) e).col ∧
      LinearIndependent ℂ (activeSubRows X e).row ∧
      (∀ k ∈ A, ∀ l, X k l = 1 ∨ X k l = -1) ∧
      (∀ k ∈ A, X k 0 = 1) ∧
      (dftMatrix 4 * rxFrameSignal (mraChannelMatrix A g) X 0).rank = 2 := by
  let A : Finset (Fin 4) := {0, 1}
  let e : Fin 2 ≃ A :=
    { toFun := fun j ↦ if j = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      invFun := fun a ↦ if a.1 = 0 then 0 else 1
      left_inv := fun j ↦ by fin_cases j <;> simp
      right_inv := fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [A] at ha ⊢ }
  let g : Fin 4 → Fin 4 → ℂ := fun k n ↦ (dftMatrix 4)ᴴ n k
  let X : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![1, 1, 1, 1], ![1, -1, 1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  have hunit : dftMatrix 4 * (dftMatrix 4)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (dftMatrix_mem_unitaryGroup 4)
  have he0 : (e 0).1 = 0 := rfl
  have he1 : (e 1).1 = 1 := rfl
  have hH_entry : ∀ (i : Fin 4) (j : Fin 2),
      activeSubCols (dftMatrix 4 * mraChannelMatrix A g) e i j =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    intro i j
    rw [activeSubCols_apply, Matrix.mul_apply]
    have hmem : (e j).1 ∈ A := (e j).2
    have hmul : ∑ m : Fin 4, dftMatrix 4 i m * mraChannelMatrix A g m (e j).1 =
        (dftMatrix 4 * (dftMatrix 4)ᴴ) i (e j).1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [g, mraChannelMatrix_apply, hmem]
    rw [hmul, hunit, Matrix.one_apply]
    fin_cases j <;> fin_cases i <;> simp [he0, he1]
  have hH : LinearIndependent ℂ (activeSubCols (dftMatrix 4 * mraChannelMatrix A g) e).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hrow := congr_fun hc ⟨j.1, by omega⟩
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, hH_entry, Pi.zero_apply] at hrow
    fin_cases j <;> simpa using hrow
  have hX : LinearIndependent ℂ (activeSubRows X e).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, activeSubRows_apply, he0, he1, X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.zero_apply] at h0 h1
    fin_cases j
    · have h2 : (2 : ℂ) * c 0 = 0 := by linear_combination h0 + h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have h2 : (2 : ℂ) * c 1 = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨A, e, g, X, by decide, hH, hX, ?_, ?_,
    prop_rank_noiseless_angular_mra A e g X (by decide) (by decide) hH hX⟩
  · intro k hk l
    fin_cases k <;> fin_cases l <;> simp [A, X] at hk ⊢
  · intro k hk
    fin_cases k <;> simp [A, X] at hk ⊢

private def sharpChannelH : Matrix (Fin 5) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def sharpSignalX : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 0, 3 => 1
    | 0, 4 => -1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => -1
    | 1, 3 => 1
    | 1, 4 => 1
    | 2, 0 => 1
    | 2, 1 => -1
    | 2, 2 => 1
    | 2, 3 => -1
    | 2, 4 => -1
    | 3, 0 => 1
    | 3, 1 => -1
    | 3, 2 => -1
    | 3, 3 => -1
    | 3, 4 => 1
    | _, _ => 0

private theorem sharpChannelH_linearIndependent : LinearIndependent ℂ sharpChannelH.col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hrow := congr_fun hc ⟨j.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.col_apply, sharpChannelH, Matrix.of_apply] at hrow
  have hj : (∑ x : Fin 4, if (j : ℕ) = (x : ℕ) then c x else 0) = c j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx
      simp [Fin.val_ne_of_ne hx.symm]
    · simp
  simpa [hj] using hrow

private theorem sharpSignalX_pm_one (i : Fin 4) (j : Fin 5) :
    sharpSignalX i j = 1 ∨ sharpSignalX i j = -1 := by
  fin_cases i <;> fin_cases j <;> simp [sharpSignalX]

private theorem sharpSignalX_pilot (i : Fin 4) : sharpSignalX i 0 = 1 := by
  fin_cases i <;> simp [sharpSignalX]

private theorem sharpSignalX_ids :
    (sharpSignalX 0 1 = 1 ∧ sharpSignalX 0 2 = 1) ∧
    (sharpSignalX 1 1 = 1 ∧ sharpSignalX 1 2 = -1) ∧
    (sharpSignalX 2 1 = -1 ∧ sharpSignalX 2 2 = 1) ∧
    (sharpSignalX 3 1 = -1 ∧ sharpSignalX 3 2 = -1) := by
  simp [sharpSignalX]

private theorem sharpSignalX_row_injective : Function.Injective sharpSignalX.row := by
  intro i₁ i₂ h
  have h1 : sharpSignalX i₁ 1 = sharpSignalX i₂ 1 := congr_fun h 1
  have h2 : sharpSignalX i₁ 2 = sharpSignalX i₂ 2 := congr_fun h 2
  have h_id : 2 * sharpSignalX i₁ 1 + sharpSignalX i₁ 2 =
      2 * sharpSignalX i₂ 1 + sharpSignalX i₂ 2 := by
    rw [h1, h2]
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | rfl
    | (dsimp only at h_id; norm_num [sharpSignalX] at h_id)

private theorem sharpSignalX_row_relation :
    sharpSignalX.row 0 + sharpSignalX.row 3 = sharpSignalX.row 1 + sharpSignalX.row 2 := by
  ext j
  fin_cases j <;> simp [sharpSignalX]

/-- Sharpness check for the noiseless signal rank identity (`SubSec_rankSel`): an explicit
`5 × 4` full-column-rank matrix `H_act` and `4 × 5` BPSK matrix `X_act` (with constant pilot `1` in
column `0` and pairwise distinct rows bearing all four 2-bit IDs `(±1, ±1)` in columns `1–2`)
satisfying `row 0 + row 3 = row 1 + row 2`, for which `(H_act * X_act).rank < 4`. Thus linear
independence of the active rows cannot be omitted. -/
theorem sharpness_rank_without_linear_independence :
    ∃ (H_act : Matrix (Fin 5) (Fin 4) ℂ) (X_act : Matrix (Fin 4) (Fin 5) ℂ),
      LinearIndependent ℂ H_act.col ∧
      (∀ i j, X_act i j = 1 ∨ X_act i j = -1) ∧
      (∀ i, X_act i 0 = 1) ∧
      (X_act 0 1 = 1 ∧ X_act 0 2 = 1) ∧
      (X_act 1 1 = 1 ∧ X_act 1 2 = -1) ∧
      (X_act 2 1 = -1 ∧ X_act 2 2 = 1) ∧
      (X_act 3 1 = -1 ∧ X_act 3 2 = -1) ∧
      Function.Injective X_act.row ∧
      X_act.row 0 + X_act.row 3 = X_act.row 1 + X_act.row 2 ∧
      (H_act * X_act).rank < 4 := by
  refine ⟨sharpChannelH, sharpSignalX, sharpChannelH_linearIndependent, sharpSignalX_pm_one,
    sharpSignalX_pilot, sharpSignalX_ids.1, sharpSignalX_ids.2.1, sharpSignalX_ids.2.2.1,
    sharpSignalX_ids.2.2.2, sharpSignalX_row_injective, sharpSignalX_row_relation, ?_⟩
  let S : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ (Set.range fun i : Fin 3 ↦ sharpSignalX.row i.castSucc)
  have hS_dim : Module.finrank ℂ S ≤ 3 :=
    (finrank_range_le_card (R := ℂ) (fun i : Fin 3 ↦ sharpSignalX.row i.castSucc)).trans_eq
      (Fintype.card_fin 3)
  have hmem : ∀ i : Fin 4, sharpSignalX.row i ∈ S := by
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · change sharpSignalX.row 3 ∈ S
      have h3 : sharpSignalX.row 3 =
          sharpSignalX.row 1 + sharpSignalX.row 2 - sharpSignalX.row 0 :=
        eq_sub_of_add_eq' sharpSignalX_row_relation
      rw [h3]
      exact S.sub_mem (S.add_mem (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩))
        (Submodule.subset_span ⟨0, rfl⟩)
  have hspan : Submodule.span ℂ (Set.range sharpSignalX.row) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hX_rank : sharpSignalX.rank ≤ 3 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono hspan).trans hS_dim
  exact lt_of_le_of_lt ((noiselessRank_le_min sharpChannelH sharpSignalX).trans
    ((min_le_right _ _).trans hX_rank)) (by decide)

/-! ### Complex SVD and Signal/Noise Subspace Decomposition -/

/-- Rectangular `N × L` complex singular-value matrix `Σ` placing `(σ k : ℂ)` on the main
diagonal `(i : ℕ) = (j : ℕ)` for `k < min N L` and `0` off the diagonal. -/
def sigmaRectMatrix (N L : ℕ) (σ : Fin (min N L) → ℝ) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun (i : Fin N) (j : Fin L) ↦
    if h : (i : ℕ) = (j : ℕ) then ((σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ) else 0

/-- Defining equation for `sigmaRectMatrix`. -/
theorem sigmaRectMatrix_def (N L : ℕ) (σ : Fin (min N L) → ℝ) :
    sigmaRectMatrix N L σ =
      Matrix.of fun (i : Fin N) (j : Fin L) ↦
        if h : (i : ℕ) = (j : ℕ) then ((σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ)
        else 0 :=
  (rfl)

/-- Entrywise evaluation of `sigmaRectMatrix`. -/
@[simp]
theorem sigmaRectMatrix_apply (N L : ℕ) (σ : Fin (min N L) → ℝ) (i : Fin N) (j : Fin L) :
    sigmaRectMatrix N L σ i j =
      if h : (i : ℕ) = (j : ℕ) then ((σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ) else 0 :=
  (rfl)

/-- Additivity of `sigmaRectMatrix` in the singular-value vector `σ`. -/
theorem sigmaRectMatrix_add (N L : ℕ) (σ₁ σ₂ : Fin (min N L) → ℝ) :
    sigmaRectMatrix N L (σ₁ + σ₂) = sigmaRectMatrix N L σ₁ + sigmaRectMatrix N L σ₂ := by
  ext i j
  simp only [sigmaRectMatrix_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs with h
  · push_cast; rfl
  · simp

/-- `sigmaRectMatrix` vanishes when the singular-value vector is zero. -/
@[simp]
theorem sigmaRectMatrix_zero (N L : ℕ) :
    sigmaRectMatrix N L 0 = 0 := by
  ext i j
  simp [sigmaRectMatrix_apply]

/-- Complex rectangular singular value decomposition: every `Y : Matrix (Fin N) (Fin L) ℂ` factors
as `Y = U * sigmaRectMatrix N L σ * Vᴴ` with `U ∈ unitaryGroup (Fin N) ℂ`,
`V ∈ unitaryGroup (Fin L) ℂ`, and `σ k = (Matrix.toEuclideanLin Y).singularValues k` nonnegative and
nonincreasing. -/
theorem exists_complex_svd {N L : ℕ} (Y : Matrix (Fin N) (Fin L) ℂ) :
    ∃ (U : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (Fin L) (Fin L) ℂ)
      (σ : Fin (min N L) → ℝ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin L) ℂ ∧
      (∀ k, 0 ≤ σ k) ∧
      Antitone σ ∧
      (∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k) ∧
      Y = U * sigmaRectMatrix N L σ * Vᴴ := by
  let A : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := Matrix.toEuclideanLin Y
  let e : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)) :=
    EuclideanSpace.basisFun (Fin L) ℂ
  let f : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    EuclideanSpace.basisFun (Fin N) ℂ
  obtain ⟨uIso, vIso, hA⟩ := LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp A e f
  let σ : Fin (min N L) → ℝ := fun k ↦ A.singularValues k
  let D : Matrix (Fin N) (Fin L) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (A.singularValues i : ℂ) else 0
  have hD : D = sigmaRectMatrix N L σ := by
    ext j i
    simp only [D, Matrix.of_apply, sigmaRectMatrix_apply]
    split_ifs with h
    · simp only [σ, h]
    · rfl
  let U : Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toMatrix f.toBasis f.toBasis (uIso : _ →ₗ[ℂ] _)
  let V₀ : Matrix (Fin L) (Fin L) ℂ :=
    LinearMap.toMatrix e.toBasis e.toBasis (vIso : _ →ₗ[ℂ] _)
  let V : Matrix (Fin L) (Fin L) ℂ := V₀ᴴ
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    uIso.toMatrix_mem_unitaryGroup f f
  have hV₀ : V₀ ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    vIso.toMatrix_mem_unitaryGroup e e
  have hV : V ∈ Matrix.unitaryGroup (Fin L) ℂ := by
    change star V₀ ∈ unitary (Matrix (Fin L) (Fin L) ℂ)
    exact Unitary.star_mem hV₀
  refine ⟨U, V, σ, hU, hV, fun k ↦ A.singularValues_nonneg k,
    fun _ _ hk ↦ A.singularValues_antitone hk, fun _ ↦ rfl, ?_⟩
  have hA_mat : A = Matrix.toLin e.toBasis f.toBasis Y := by
    dsimp only [A, e, f]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hY_mat :
      LinearMap.toMatrix e.toBasis f.toBasis A =
        LinearMap.toMatrix e.toBasis f.toBasis
          ((uIso : _ →ₗ[ℂ] _) ∘ₗ Matrix.toLin e.toBasis f.toBasis D ∘ₗ (vIso : _ →ₗ[ℂ] _)) :=
    congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  rw [hA_mat, LinearMap.toMatrix_toLin, LinearMap.toMatrix_comp (v₂ := f.toBasis),
    LinearMap.toMatrix_comp (v₂ := e.toBasis), LinearMap.toMatrix_toLin, hD] at hY_mat
  simpa only [U, V, V₀, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hY_mat

/-- Binary singular-value mask selecting the first `K_a` signal components `k < K_a`. -/
def signalSingularMask {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) (k : Fin M) : ℝ :=
  if (k : ℕ) < Ka then σ k else 0

/-- Defining equation for `signalSingularMask`. -/
theorem signalSingularMask_def {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) :
    signalSingularMask Ka σ = fun (k : Fin M) ↦ if (k : ℕ) < Ka then σ k else 0 :=
  (rfl)

/-- Entrywise evaluation of `signalSingularMask`. -/
@[simp]
theorem signalSingularMask_apply {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) (k : Fin M) :
    signalSingularMask Ka σ k = if (k : ℕ) < Ka then σ k else 0 :=
  (rfl)

/-- Binary singular-value mask selecting the remaining noise components `K_a ≤ k`. -/
def noiseSingularMask {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) (k : Fin M) : ℝ :=
  if Ka ≤ (k : ℕ) then σ k else 0

/-- Defining equation for `noiseSingularMask`. -/
theorem noiseSingularMask_def {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) :
    noiseSingularMask Ka σ = fun (k : Fin M) ↦ if Ka ≤ (k : ℕ) then σ k else 0 :=
  (rfl)

/-- Entrywise evaluation of `noiseSingularMask`. -/
@[simp]
theorem noiseSingularMask_apply {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) (k : Fin M) :
    noiseSingularMask Ka σ k = if Ka ≤ (k : ℕ) then σ k else 0 :=
  (rfl)

/-- Signal and noise singular-value masks sum back to `σ`. -/
theorem signalSingularMask_add_noiseSingularMask {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) :
    signalSingularMask Ka σ + noiseSingularMask Ka σ = σ := by
  ext k
  simp only [Pi.add_apply, signalSingularMask_apply, noiseSingularMask_apply]
  split_ifs with h₁ h₂
  · omega
  · simp
  · simp
  · omega

/-- Signal and noise singular-value masks have disjoint supports. -/
theorem signalSingularMask_mul_noiseSingularMask {M : ℕ} (Ka : ℕ) (σ : Fin M → ℝ) (k : Fin M) :
    signalSingularMask Ka σ k * noiseSingularMask Ka σ k = 0 := by
  simp only [signalSingularMask_apply, noiseSingularMask_apply]
  split_ifs with h₁ h₂
  · omega
  · simp
  · simp
  · simp

/-- Signal-subspace matrix `Y_s = U Σ_s Vᴴ` built from the leading `K_a` singular components
(`SubSec_rankSel`). -/
def signalSubspace {N L : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) : Matrix (Fin N) (Fin L) ℂ :=
  U * sigmaRectMatrix N L (signalSingularMask Ka σ) * Vᴴ

/-- Defining equation for `signalSubspace`. -/
theorem signalSubspace_def {N L : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) :
    signalSubspace U σ V Ka = U * sigmaRectMatrix N L (signalSingularMask Ka σ) * Vᴴ :=
  (rfl)

/-- Noise-subspace matrix `Y_n = U Σ_n Vᴴ` built from the trailing singular components `K_a ≤ k`
(`SubSec_rankSel`). -/
def noiseSubspace {N L : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) : Matrix (Fin N) (Fin L) ℂ :=
  U * sigmaRectMatrix N L (noiseSingularMask Ka σ) * Vᴴ

/-- Defining equation for `noiseSubspace`. -/
theorem noiseSubspace_def {N L : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) :
    noiseSubspace U σ V Ka = U * sigmaRectMatrix N L (noiseSingularMask Ka σ) * Vᴴ :=
  (rfl)

/-- Additive SVD subspace splitting `U Σ Vᴴ = Y_s + Y_n` (`SubSec_rankSel`). -/
theorem svd_subspace_split {N L : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) :
    U * sigmaRectMatrix N L σ * Vᴴ = signalSubspace U σ V Ka + noiseSubspace U σ V Ka := by
  rw [signalSubspace_def, noiseSubspace_def]
  conv_lhs => rw [← signalSingularMask_add_noiseSingularMask Ka σ]
  rw [sigmaRectMatrix_add, Matrix.mul_add, Matrix.add_mul]

private theorem conjTranspose_sigmaRectMatrix_mul_eq_zero {N L : ℕ}
    {σ₁ σ₂ : Fin (min N L) → ℝ} (hdisj : ∀ k, σ₁ k * σ₂ k = 0) :
    (sigmaRectMatrix N L σ₁)ᴴ * sigmaRectMatrix N L σ₂ = 0 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sigmaRectMatrix_apply,
    Matrix.zero_apply, RCLike.star_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h1 h2 <;> simp [← Complex.ofReal_mul, hdisj]

private theorem sigmaRectMatrix_mul_conjTranspose_eq_zero {N L : ℕ}
    {σ₁ σ₂ : Fin (min N L) → ℝ} (hdisj : ∀ k, σ₁ k * σ₂ k = 0) :
    sigmaRectMatrix N L σ₁ * (sigmaRectMatrix N L σ₂)ᴴ = 0 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sigmaRectMatrix_apply,
    Matrix.zero_apply, RCLike.star_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h1 h2
  · have hk1 : (⟨i₁.1, lt_min i₁.isLt (h1 ▸ j.isLt)⟩ : Fin (min N L)) =
        ⟨i₂.1, lt_min i₂.isLt (h2 ▸ j.isLt)⟩ := Fin.ext (h1.trans h2.symm)
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, hk1, hdisj, Complex.ofReal_zero]
  · simp
  · simp
  · simp

/-- Column-space orthogonality `Y_sᴴ Y_n = 0` between signal and noise SVD subspaces when `U` is
unitary. -/
theorem signalSubspace_conjTranspose_mul_noiseSubspace {N L : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (σ : Fin (min N L) → ℝ) (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) :
    (signalSubspace U σ V Ka)ᴴ * noiseSubspace U σ V Ka = 0 := by
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmid :=
    conjTranspose_sigmaRectMatrix_mul_eq_zero (signalSingularMask_mul_noiseSingularMask Ka σ)
  calc (signalSubspace U σ V Ka)ᴴ * noiseSubspace U σ V Ka
    _ = V * (sigmaRectMatrix N L (signalSingularMask Ka σ))ᴴ * (Uᴴ * U) *
          sigmaRectMatrix N L (noiseSingularMask Ka σ) * Vᴴ := by
      simp only [signalSubspace_def, noiseSubspace_def, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 0 := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc, hmid, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Row-space orthogonality `Y_s Y_nᴴ = 0` between signal and noise SVD subspaces when `V` is
unitary. -/
theorem signalSubspace_mul_conjTranspose_noiseSubspace {N L : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (σ : Fin (min N L) → ℝ)
    {V : Matrix (Fin L) (Fin L) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin L) ℂ) (Ka : ℕ) :
    signalSubspace U σ V Ka * (noiseSubspace U σ V Ka)ᴴ = 0 := by
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hmid :=
    sigmaRectMatrix_mul_conjTranspose_eq_zero (signalSingularMask_mul_noiseSingularMask Ka σ)
  calc signalSubspace U σ V Ka * (noiseSubspace U σ V Ka)ᴴ
    _ = U * sigmaRectMatrix N L (signalSingularMask Ka σ) * (Vᴴ * V) *
          (sigmaRectMatrix N L (noiseSingularMask Ka σ))ᴴ * Uᴴ := by
      simp only [signalSubspace_def, noiseSubspace_def, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = 0 := by rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc, hmid, Matrix.mul_zero,
      Matrix.zero_mul]

/-- Pythagorean Frobenius norm decomposition `‖Y_s + Y_n‖² = ‖Y_s‖² + ‖Y_n‖²` for unitary `U`. -/
theorem frobenius_norm_sq_svd_split {N L : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (σ : Fin (min N L) → ℝ) (V : Matrix (Fin L) (Fin L) ℂ) (Ka : ℕ) :
    ‖signalSubspace U σ V Ka + noiseSubspace U σ V Ka‖ ^ 2 =
      ‖signalSubspace U σ V Ka‖ ^ 2 + ‖noiseSubspace U σ V Ka‖ ^ 2 := by
  have hinner : ⟪signalSubspace U σ V Ka, noiseSubspace U σ V Ka⟫_ℂ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      signalSubspace_conjTranspose_mul_noiseSubspace hU σ V Ka, Matrix.trace_zero]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (signalSubspace U σ V Ka) (noiseSubspace U σ V Ka) hinner

/-- Every singular value at index `k ≥ K_a` vanishes when `Y.rank ≤ K_a`. -/
theorem singularValues_eq_zero_of_rank_le {N L M Ka : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℂ} {σ : Fin M → ℝ}
    (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k) (hrank : Y.rank ≤ Ka) :
    ∀ k : Fin M, Ka ≤ (k : ℕ) → σ k = 0 := by
  intro k hk
  rw [hσ k, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact hrank.trans hk

/-- In the noiseless / rank-`≤ K_a` regime, every singular value with index `k ≥ K_a` vanishes,
the noise subspace `Y_n` is zero, and `Y` coincides with its signal subspace `Y_s`. -/
theorem noiseSubspace_eq_zero_of_rank_le {N L Ka : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℂ} {U : Matrix (Fin N) (Fin N) ℂ}
    {σ : Fin (min N L) → ℝ} {V : Matrix (Fin L) (Fin L) ℂ}
    (hY : Y = U * sigmaRectMatrix N L σ * Vᴴ)
    (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k) (hrank : Y.rank ≤ Ka) :
    (∀ k : Fin (min N L), Ka ≤ (k : ℕ) → σ k = 0) ∧
      noiseSubspace U σ V Ka = 0 ∧ Y = signalSubspace U σ V Ka := by
  have hzero := singularValues_eq_zero_of_rank_le hσ hrank
  have hmask : noiseSingularMask Ka σ = 0 := by
    ext k; simp only [noiseSingularMask_apply, Pi.zero_apply]
    split_ifs with hk
    · exact hzero k hk
    · rfl
  have hnoise : noiseSubspace U σ V Ka = 0 := by
    rw [noiseSubspace_def, hmask, sigmaRectMatrix_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hzero, hnoise, by rw [hY, svd_subspace_split, hnoise, add_zero]⟩

/-! ### Singular Value Ratio Rank Estimator (`Eq_rankSel`) -/

/-- Pairwise ratio `σ k / σ (k + 1)` of adjacent singular values (`Eq_rankSel`). -/
def singularValueRatio {M : ℕ} (σ : Fin M → ℝ) (k : Fin (M - 1)) : ℝ :=
  σ ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ / σ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩

/-- Defining equation for `singularValueRatio`. -/
theorem singularValueRatio_def {M : ℕ} (σ : Fin M → ℝ) : singularValueRatio σ =
    fun k ↦ σ ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ / σ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := (rfl)

/-- Entrywise evaluation of `singularValueRatio`. -/
@[simp] theorem singularValueRatio_apply {M : ℕ} (σ : Fin M → ℝ) (k : Fin (M - 1)) :
    singularValueRatio σ k =
      σ ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ / σ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := (rfl)

/-- Every singular value with index `k < Y.rank` is strictly positive when `Y.rank ≤ M`. -/
theorem singularValue_pos_of_lt_rank {N L M : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℂ} {σ : Fin M → ℝ}
    (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k)
    (hrank : Y.rank ≤ M) {k : ℕ} (hk : k < Y.rank) :
    0 < σ ⟨k, hk.trans_le hrank⟩ := by
  rw [hσ ⟨k, hk.trans_le hrank⟩, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact hk

/-- When `(k : ℕ) + 1 < Y.rank`, both adjacent singular values are strictly positive, so the
pairwise ratio `singularValueRatio σ k` is strictly positive and at least `1`. -/
theorem singularValueRatio_pos_of_succ_lt_rank {N L M : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℂ} {σ : Fin M → ℝ}
    (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k)
    {k : Fin (M - 1)} (hk : (k : ℕ) + 1 < Y.rank) :
    0 < singularValueRatio σ k ∧ 1 ≤ singularValueRatio σ k := by
  have hk0 : 0 < σ ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ := by
    rw [hσ, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    change (k : ℕ) < Y.rank; omega
  have hk1 : 0 < σ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
    rw [hσ, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hk
  have hle : σ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ≤ σ ⟨k.1, Nat.lt_of_lt_pred k.isLt⟩ := by
    rw [hσ, hσ]; exact (Matrix.toEuclideanLin Y).singularValues_antitone (Nat.le_succ k.1)
  rw [singularValueRatio_apply]
  exact ⟨div_pos hk0 hk1, (one_le_div hk1).mpr hle⟩

/-- When `Y` has rank at least `M` (for example, full-rank noisy `Y` with `M = min N L`), every
adjacent singular value ratio is strictly positive and at least `1`. -/
theorem singularValueRatio_pos_of_le_rank {N L M : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℂ} {σ : Fin M → ℝ}
    (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k)
    (hrank : M ≤ Y.rank) (k : Fin (M - 1)) :
    0 < singularValueRatio σ k ∧ 1 ≤ singularValueRatio σ k :=
  singularValueRatio_pos_of_succ_lt_rank hσ ((Nat.add_lt_of_lt_sub k.isLt).trans_le hrank)

private theorem exists_max_singularValueRatio {M : ℕ} (σ : Fin M → ℝ) (hM : 1 < M) :
    ∃ k : Fin (M - 1), ∀ j : Fin (M - 1), singularValueRatio σ j ≤ singularValueRatio σ k := by
  have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty :=
    ⟨⟨0, Nat.sub_pos_of_lt hM⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (singularValueRatio σ) hne
  exact ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩

/-- SVD-based rank selection estimator `K̂_a = arg max_k (σ_k / σ_{k+1}) + 1` in 1-based count
(`Eq_rankSel`) for `1 < M`. -/
def svdRankEstimate {M : ℕ} (σ : Fin M → ℝ) (hM : 1 < M) : ℕ :=
  (Classical.choose (exists_max_singularValueRatio σ hM)).1 + 1

/-- Specification of `svdRankEstimate`: it satisfies `1 ≤ K̂_a < M` and its zero-based index
`K̂_a - 1` maximizes `singularValueRatio σ` over `Fin (M - 1)`. -/
theorem svdRankEstimate_spec {M : ℕ} (σ : Fin M → ℝ) (hM : 1 < M) :
    ∃ hlt : svdRankEstimate σ hM - 1 < M - 1,
      1 ≤ svdRankEstimate σ hM ∧ svdRankEstimate σ hM < M ∧
      ∀ j : Fin (M - 1),
        singularValueRatio σ j ≤ singularValueRatio σ ⟨svdRankEstimate σ hM - 1, hlt⟩ := by
  set k := Classical.choose (exists_max_singularValueRatio σ hM)
  have hk := Classical.choose_spec (exists_max_singularValueRatio σ hM)
  have hval : svdRankEstimate σ hM - 1 = k.1 := Nat.add_sub_cancel _ 1
  refine ⟨hval ▸ k.isLt, by simp only [svdRankEstimate]; omega,
    by have := k.isLt; simp only [svdRankEstimate]; omega, fun j ↦ ?_⟩
  have hfin : (⟨svdRankEstimate σ hM - 1, hval ▸ k.isLt⟩ : Fin (M - 1)) = k := Fin.ext hval
  rw [hfin]; exact hk j

/-- Whenever a unique index `k₀ : Fin (M - 1)` achieves the strict maximum pairwise singular value
ratio, `svdRankEstimate σ hM` equals `k₀ + 1`. -/
theorem svdRankEstimate_eq_of_strictMax {M : ℕ} (σ : Fin M → ℝ) (hM : 1 < M)
    (k₀ : Fin (M - 1)) (hmax : ∀ j, j ≠ k₀ → singularValueRatio σ j < singularValueRatio σ k₀) :
    svdRankEstimate σ hM = (k₀ : ℕ) + 1 := by
  obtain ⟨hlt, _, _, hle⟩ := svdRankEstimate_spec σ hM
  have hkk₀ : (⟨svdRankEstimate σ hM - 1, hlt⟩ : Fin (M - 1)) = k₀ :=
    by_contra fun hne ↦ (hmax _ hne).not_ge (hle k₀)
  have h1 : 1 ≤ svdRankEstimate σ hM := by simp only [svdRankEstimate]; omega
  have hval : svdRankEstimate σ hM - 1 = k₀.1 := congrArg Fin.val hkk₀
  omega

/-- Weyl's two-sided singular value perturbation bound `|σ_k(Z + N) - σ_k(Z)| ≤ σ_0(N)`
(`SubSec_rankSel`). -/
theorem singularValues_add_sub_le {N_rx L : ℕ}
    (Z N : Matrix (Fin N_rx) (Fin L) ℂ) (k : ℕ) :
    |(Matrix.toEuclideanLin (Z + N)).singularValues k -
        (Matrix.toEuclideanLin Z).singularValues k| ≤
      (Matrix.toEuclideanLin N).singularValues 0 := by
  have hhi : (Matrix.toEuclideanLin (Z + N)).singularValues k ≤
      (Matrix.toEuclideanLin Z).singularValues k + (Matrix.toEuclideanLin N).singularValues 0 := by
    simpa only [map_add, add_zero] using
      LinearMap.singularValues_add_le (Matrix.toEuclideanLin Z) (Matrix.toEuclideanLin N) k 0
  have hneg : (-Matrix.toEuclideanLin N).singularValues 0 =
      (Matrix.toEuclideanLin N).singularValues 0 := by
    rw [← neg_one_smul ℂ (Matrix.toEuclideanLin N), LinearMap.singularValues_smul]; simp
  have hlo : (Matrix.toEuclideanLin Z).singularValues k ≤
      (Matrix.toEuclideanLin (Z + N)).singularValues k +
        (Matrix.toEuclideanLin N).singularValues 0 := by
    simpa only [add_neg_cancel_right, map_add, add_zero, hneg] using
      LinearMap.singularValues_add_le
        (Matrix.toEuclideanLin Z + Matrix.toEuclideanLin N) (-Matrix.toEuclideanLin N) k 0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- High-SNR rank selection recovery (`Eq_rankSel`, `SubSec_rankSel`): when `Y = Z + N` with
`Z.rank = K_a`, `1 ≤ K_a < M = min N_rx L`, noise operator norm `ε = σ_0(N) ∈ (0, σ_{K_a - 1}(Z))`,
and positive noise floor `δ ≤ σ_k(Y)` (`k ≥ K_a`) separating both the signal ratio gap
`(σ_0(Z) + ε) / (σ_{K_a - 1}(Z) - ε)` and noise ratio bound `ε / δ` below
`(σ_{K_a - 1}(Z) - ε) / ε`, `svdRankEstimate σ hM` recovers `K_a` unambiguously. -/
theorem svdRankEstimate_eq_of_high_snr {N_rx L Ka : ℕ}
    {Y Z N : Matrix (Fin N_rx) (Fin L) ℂ} {σ : Fin (min N_rx L) → ℝ}
    (hY : Y = Z + N) (hrank : Z.rank = Ka) (hKa_pos : 1 ≤ Ka) (hKa_lt : Ka < min N_rx L)
    (hM : 1 < min N_rx L) (hσ : ∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ k : Fin (min N_rx L), Ka ≤ (k : ℕ) → δ ≤ σ k)
    (hε_pos : 0 < (Matrix.toEuclideanLin N).singularValues 0)
    (hε_lt : (Matrix.toEuclideanLin N).singularValues 0 <
      (Matrix.toEuclideanLin Z).singularValues (Ka - 1))
    (hgap_sig :
      ((Matrix.toEuclideanLin Z).singularValues 0 + (Matrix.toEuclideanLin N).singularValues 0) /
        ((Matrix.toEuclideanLin Z).singularValues (Ka - 1) -
          (Matrix.toEuclideanLin N).singularValues 0) <
      ((Matrix.toEuclideanLin Z).singularValues (Ka - 1) -
          (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0)
    (hgap_noise :
      (Matrix.toEuclideanLin N).singularValues 0 / δ <
      ((Matrix.toEuclideanLin Z).singularValues (Ka - 1) -
          (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0) :
    svdRankEstimate σ hM = Ka := by
  let sZ : ℕ → ℝ := fun i ↦ (Matrix.toEuclideanLin Z).singularValues i
  let ε : ℝ := (Matrix.toEuclideanLin N).singularValues 0
  let idx0 (i : Fin (min N_rx L - 1)) : Fin (min N_rx L) := ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩
  let idx1 (i : Fin (min N_rx L - 1)) : Fin (min N_rx L) := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hpert_lo (k : Fin (min N_rx L)) : sZ k - ε ≤ σ k := by
    have h : |σ k - sZ k| ≤ ε := by rw [hσ k, hY]; exact singularValues_add_sub_le Z N k
    linarith [(abs_le.mp h).1]
  have hpert_hi (k : Fin (min N_rx L)) : σ k ≤ sZ k + ε := by
    have h : |σ k - sZ k| ≤ ε := by rw [hσ k, hY]; exact singularValues_add_sub_le Z N k
    linarith [(abs_le.mp h).2]
  have hsZ_zero {i : ℕ} (hi : Ka ≤ i) : sZ i = 0 := by
    dsimp only [sZ]; rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]; exact hi
  let k₀ : Fin (min N_rx L - 1) := ⟨Ka - 1, by omega⟩
  have hnum₀ : sZ (Ka - 1) - ε ≤ σ (idx0 k₀) := hpert_lo (idx0 k₀)
  have hden₀_pos : 0 < σ (idx1 k₀) :=
    lt_of_lt_of_le hδ_pos (hδ_le _ (by dsimp only [idx1, k₀]; omega))
  have hden₀_le : σ (idx1 k₀) ≤ ε := by
    have := hsZ_zero (show Ka ≤ (idx1 k₀).1 by change Ka ≤ (Ka - 1) + 1; omega)
    linarith [hpert_hi (idx1 k₀)]
  have hk₀_ge : (sZ (Ka - 1) - ε) / ε ≤ singularValueRatio σ k₀ :=
    div_le_div₀ ((sub_nonneg.mpr hε_lt.le).trans hnum₀) hnum₀ hden₀_pos hden₀_le
  suffices hmax : ∀ j : Fin (min N_rx L - 1), j ≠ k₀ →
      singularValueRatio σ j < singularValueRatio σ k₀ by
    rw [svdRankEstimate_eq_of_strictMax σ hM k₀ hmax]; dsimp only [k₀]; omega
  intro j hj
  rcases lt_or_gt_of_ne (fun h ↦ hj (Fin.ext h)) with hjlt | hjgt
  · dsimp only [k₀] at hjlt
    have hnum : σ (idx0 j) ≤ sZ 0 + ε := by
      have := (Matrix.toEuclideanLin Z).singularValues_antitone (Nat.zero_le j.1)
      linarith [hpert_hi (idx0 j)]
    have hden : sZ (Ka - 1) - ε ≤ σ (idx1 j) := by
      have := (Matrix.toEuclideanLin Z).singularValues_antitone (show j.1 + 1 ≤ Ka - 1 by omega)
      linarith [hpert_lo (idx1 j)]
    exact lt_of_le_of_lt (div_le_div₀
      (add_nonneg ((Matrix.toEuclideanLin Z).singularValues_nonneg 0) hε_pos.le)
      hnum (sub_pos.mpr hε_lt) hden) (lt_of_lt_of_le hgap_sig hk₀_ge)
  · dsimp only [k₀] at hjgt
    have hnum : σ (idx0 j) ≤ ε := by
      have := hsZ_zero (show Ka ≤ j.1 by omega); linarith [hpert_hi (idx0 j)]
    exact lt_of_le_of_lt (div_le_div₀ hε_pos.le hnum hδ_pos (hδ_le _ (by dsimp only [idx1]; omega)))
      (lt_of_lt_of_le hgap_noise hk₀_ge)

/-- Joint non-vacuity witness for `svdRankEstimate_eq_of_high_snr` on a `3 × 3` complex matrix
with `K_a = 1`, `Z = diag(10, 0, 0)`, noise `N = diag(1/10, 1/10, 1/10)`, `ε = 1/10`, and
`δ = 1/10`, verifying that all spectral-gap hypotheses are simultaneously satisfiable and
`svdRankEstimate` recovers `K_a = 1`. -/
theorem nonvacuity_svdRankEstimate_eq_of_high_snr :
    ∃ (Y Z N : Matrix (Fin 3) (Fin 3) ℂ) (σ : Fin (min 3 3) → ℝ) (hM : 1 < min 3 3) (δ : ℝ),
      Y = Z + N ∧ Z.rank = 1 ∧ 1 < min 3 3 ∧
      (∀ k, σ k = (Matrix.toEuclideanLin Y).singularValues k) ∧
      0 < δ ∧ (∀ k : Fin (min 3 3), 1 ≤ (k : ℕ) → δ ≤ σ k) ∧
      0 < (Matrix.toEuclideanLin N).singularValues 0 ∧
      (Matrix.toEuclideanLin N).singularValues 0 < (Matrix.toEuclideanLin Z).singularValues 0 ∧
      ((Matrix.toEuclideanLin Z).singularValues 0 + (Matrix.toEuclideanLin N).singularValues 0) /
        ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) <
      ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0 ∧
      (Matrix.toEuclideanLin N).singularValues 0 / δ <
      ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0 ∧
      svdRankEstimate σ hM = 1 := by
  let dZ : Fin 3 → ℂ := ![((10 : ℝ) : ℂ), 0, 0]
  let dN : Fin 3 → ℂ := ![((1 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)]
  let dY : Fin 3 → ℂ := ![((101 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ), ((1 / 10 : ℝ) : ℂ)]
  let Z : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal dZ
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal dN
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Z + N
  let σ : Fin (min 3 3) → ℝ := fun k ↦ (Matrix.toEuclideanLin Y).singularValues k
  have hM : 1 < min 3 3 := by decide
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  have hY_diag : Y = Matrix.diagonal dY := by
    ext i j; simp only [Y, Z, N, Matrix.add_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [dZ, dN, dY]; norm_num
  have hZ_sv0 : (Matrix.toEuclideanLin Z).singularValues 0 = 10 := by
    have hZ_lin : Matrix.toEuclideanLin Z =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dZ) := by
      dsimp only [Z, e]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hZ_lin]
    change (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dZ)).singularValues (0 : Fin 3) = 10
    rw [Matrix.singularValues_toLin_diagonal e dZ (Equiv.refl (Fin 3))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [dZ])]
    simp [dZ]
  have hN_sv0 : (Matrix.toEuclideanLin N).singularValues 0 = 1 / 10 := by
    have hN_lin : Matrix.toEuclideanLin N =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dN) := by
      dsimp only [N, e]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hN_lin]
    change
      (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dN)).singularValues (0 : Fin 3) = 1 / 10
    rw [Matrix.singularValues_toLin_diagonal e dN (Equiv.refl (Fin 3))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [dN])]
    simp [dN]
  have hY_sv : ∀ k : Fin (min 3 3), σ k = ‖dY k‖ := by
    intro k
    have hY_lin : Matrix.toEuclideanLin Y =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dY) := by
      rw [hY_diag]; dsimp only [e]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    dsimp only [σ]
    rw [hY_lin, Matrix.singularValues_toLin_diagonal e dY (Equiv.refl (Fin 3))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [dY])]
    rfl
  have hZ_sv1 : (Matrix.toEuclideanLin Z).singularValues 1 = 0 := by
    have hZ_lin : Matrix.toEuclideanLin Z =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dZ) := by
      dsimp only [Z, e]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hZ_lin]
    change (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal dZ)).singularValues (1 : Fin 3) = 0
    rw [Matrix.singularValues_toLin_diagonal e dZ (Equiv.refl (Fin 3))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [dZ])]
    simp [dZ]
  have hZ_rank : Z.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have h0 : 0 < (Matrix.toEuclideanLin Z).singularValues 0 := by linarith
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at h0
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hZ_sv1
    omega
  have hδ_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ_le : ∀ k : Fin (min 3 3), 1 ≤ (k : ℕ) → 1 / 10 ≤ σ k := by
    intro k hk; rw [hY_sv k]
    fin_cases k <;> simp at hk ⊢ <;> simp [dY]
  have hε_pos : 0 < (Matrix.toEuclideanLin N).singularValues 0 := by linarith
  have hε_lt : (Matrix.toEuclideanLin N).singularValues 0 <
      (Matrix.toEuclideanLin Z).singularValues 0 := by linarith
  have hgap_sig :
      ((Matrix.toEuclideanLin Z).singularValues 0 + (Matrix.toEuclideanLin N).singularValues 0) /
        ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) <
      ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0 := by
    rw [hZ_sv0, hN_sv0]; norm_num
  have hgap_noise :
      (Matrix.toEuclideanLin N).singularValues 0 / (1 / 10) <
      ((Matrix.toEuclideanLin Z).singularValues 0 - (Matrix.toEuclideanLin N).singularValues 0) /
        (Matrix.toEuclideanLin N).singularValues 0 := by
    rw [hZ_sv0, hN_sv0]; norm_num
  exact ⟨Y, Z, N, σ, hM, 1 / 10, rfl, hZ_rank, hM, fun _ ↦ rfl, hδ_pos, hδ_le,
    hε_pos, hε_lt, hgap_sig, hgap_noise,
    svdRankEstimate_eq_of_high_snr rfl hZ_rank le_rfl (by decide) hM (fun _ ↦ rfl)
      hδ_pos hδ_le hε_pos hε_lt hgap_sig hgap_noise⟩

end Papers.arxiv_2303_04414
