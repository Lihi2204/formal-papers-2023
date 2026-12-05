module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01951.Defs
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Calculus.Gradient
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Gradient-Flow Dynamics Along the Central Path for `arxiv-2307.01951`

This module formalizes the central-path reduction (`W_2^*`), Appendix F covariance identities
for `C = 2`, the sound `E = 0` gradient-flow monotonicity theorem, global Lipschitzness of
`∇ R` (`d = 1`), genuine `TauCeti.negativeGradientFlow` trajectories, standard-Lean-axioms
disproofs of `thm:grad_flow` under all quantifier readings, and a non-vacuity witness.
-/

public section

namespace Papers.arxiv_2307_01951

open scoped BigOperators Gradient InnerProductSpace Matrix NNReal Topology

/-! ### 1. Optimal `W2Star`, Central Risk, and Appendix F Covariance Identities -/

/-- Optimal readout matrix `W_2^*(H)` along the central path (`camera_ready.tex:1886-1887`). -/
noncomputable def W2Star {d C n : ℕ} (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (lamW2 : ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : Matrix (Fin C) (Fin d) ℝ :=
  (targetMatrix C n * Ahatᵀ * Hᵀ) * (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1)⁻¹

theorem W2Star_def {d C n : ℕ} (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamW2 : ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    W2Star Ahat lamW2 H = (targetMatrix C n * Ahatᵀ * Hᵀ) *
      (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1)⁻¹ := by unfold W2Star; rfl

/-- Central-path reduced gUFM risk `R(W_2^*(H), H)` (`camera_ready.tex:1892-1893`). -/
noncomputable def gufmCentralRisk {d C n : ℕ} (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (lamH lamW2 : ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  gufmRisk Ahat lamH lamW2 (W2Star Ahat lamW2 H) H

theorem gufmCentralRisk_def {d C n : ℕ} (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (lamH lamW2 : ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmCentralRisk Ahat lamH lamW2 H = gufmRisk Ahat lamH lamW2 (W2Star Ahat lamW2 H) H := by
  unfold gufmCentralRisk; rfl

theorem W2Star_posDef_inv {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n) (hlamW2 : 0 < lamW2)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1).PosDef :=
  Matrix.PosDef.posSemidef_add (by simpa [Matrix.mul_assoc, Matrix.transpose_mul] using
      Matrix.posSemidef_self_mul_conjTranspose (H * Ahat))
    (Matrix.PosDef.one.smul (mul_pos hlamW2 (Nat.cast_pos.mpr (Nat.mul_pos hC hn))))

theorem W2Star_isUnit_inv {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n) (hlamW2 : 0 < lamW2)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    IsUnit (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1) :=
  (W2Star_posDef_inv hC hn hlamW2 Ahat H).isUnit

private lemma frobeniusSq_add_eq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusSq (A + B) = frobeniusSq A + 2 * (A * Bᵀ).trace + frobeniusSq B := by
  have htr : (B * Aᵀ).trace = (A * Bᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [frobeniusSq_eq_trace_mul_transpose, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add, htr]; ring

private lemma W2Star_normal_eq {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n)
    (hlamW2 : 0 < lamW2) (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    W2Star Ahat lamW2 H * (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1) =
      targetMatrix C n * Ahatᵀ * Hᵀ := by
  let _ := (W2Star_isUnit_inv hC hn hlamW2 Ahat H).invertible
  rw [W2Star_def, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]

theorem W2Star_minimizes_gufmRisk {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n)
    (hlamW2 : 0 < lamW2) (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmCentralRisk Ahat lamH lamW2 H ≤ gufmRisk Ahat lamH lamW2 W2 H := by
  set N : ℝ := ((C * n : ℕ) : ℝ); set X := H * Ahat; set Y := targetMatrix C n
  set W := W2Star Ahat lamW2 H; set D := W2 - W; have hN0 : N ≠ 0 := by positivity
  have hzero : W * X * Xᵀ - Y * Xᵀ + (lamW2 * N) • W = 0 := by
    rw [sub_add_eq_add_sub, sub_eq_zero, show W * X * Xᵀ + (lamW2 * N) • W =
      W * (X * Xᵀ + (lamW2 * N) • 1) by simp [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]]
    simpa [W, X, Y, N, Matrix.mul_assoc, Matrix.transpose_mul] using
      W2Star_normal_eq hC hn hlamW2 Ahat H
  have hcross : (2 * N)⁻¹ * (2 * ((W * X - Y) * (D * X)ᵀ).trace) +
      (lamW2 / 2) * (2 * (W * Dᵀ).trace) = 0 := by
    have h0 := congrArg (fun Z ↦ N⁻¹ * (Z * Dᵀ).trace) hzero
    simp only [Matrix.zero_mul, Matrix.trace_zero, mul_zero, Matrix.add_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc] at h0
    simp only [Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.trace_sub]
    field_simp [hN0] at h0 ⊢; linarith
  have hW2 : W2 = W + D := (add_sub_cancel W W2).symm
  rw [gufmCentralRisk_def, gufmRisk_def, gufmRisk_def, show targetMatrix C n = Y from rfl,
    show W2Star Ahat lamW2 H = W from rfl, show W2 * H * Ahat - Y = (W * X - Y) + D * X by
      rw [hW2]; simp [X, Matrix.add_mul, Matrix.mul_assoc, add_sub_right_comm],
    hW2, frobeniusSq_add_eq (W * X - Y) (D * X), frobeniusSq_add_eq W D]
  have h1 := frobeniusSq_nonneg (D * X); have h2 := frobeniusSq_nonneg D
  simp only [X, N, Matrix.mul_assoc] at hcross h1 h2 ⊢
  nlinarith [show 0 ≤ (2 * N)⁻¹ by positivity, show 0 ≤ lamW2 / 2 by positivity]

/-- Expected normalized adjacency matrix `𝔼[Â]` for balanced 2-community SSBM
(`camera_ready.tex:1900-1904`). -/
noncomputable def expSSBMNormAdj (n : ℕ) (p q : ℝ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  ((n : ℝ) * (p + q))⁻¹ • Matrix.of fun (c₁, _) (c₂, _) ↦ if c₁ = c₂ then p else q

@[simp]
theorem expSSBMNormAdj_apply (n : ℕ) (p q : ℝ) (c₁ c₂ : Fin 2) (i₁ i₂ : Fin n) :
    expSSBMNormAdj n p q (c₁, i₁) (c₂, i₂) =
      ((n : ℝ) * (p + q))⁻¹ * (if c₁ = c₂ then p else q) := by simp [expSSBMNormAdj]

theorem expSSBMNormAdj_transpose (n : ℕ) (p q : ℝ) :
    (expSSBMNormAdj n p q)ᵀ = expSSBMNormAdj n p q := by ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩; simp [eq_comm]

private lemma globalMean_finTwo {d n : ℕ} (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    globalMean H = (2 : ℝ)⁻¹ • (classMean H 0 + classMean H 1) := by
  ext r; simp [globalMean_apply, classMean_apply, Fin.sum_univ_two]; ring

private lemma sigmaB_finTwo_eq_vecMulVec {d n : ℕ} (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    sigmaB H = (4 : ℝ)⁻¹ •
      Matrix.vecMulVec (classMean H 0 - classMean H 1) (classMean H 0 - classMean H 1) := by
  rw [sigmaB_def, Fin.sum_univ_two, globalMean_finTwo]
  ext r s; simp [Matrix.vecMulVec_apply]; ring

theorem two_tildeSigmaB_sub_four_sigmaB {d n : ℕ} (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    (2 : ℝ) • tildeSigmaB H - (4 : ℝ) • sigmaB H =
      Matrix.vecMulVec (classMean H 0) (classMean H 1) +
        Matrix.vecMulVec (classMean H 1) (classMean H 0) := by
  rw [tildeSigmaB_def, Fin.sum_univ_two, sigmaB_finTwo_eq_vecMulVec]
  ext r s; simp [Matrix.vecMulVec_apply]; ring

theorem tildeSigmaB_sub_sigmaG_eq_sigmaB {d n : ℕ} (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    tildeSigmaB H - sigmaG H = sigmaB H := by
  rw [sigmaG_def, globalMean_finTwo, tildeSigmaB_def, Fin.sum_univ_two,
    sigmaB_finTwo_eq_vecMulVec]; ext r s; simp [Matrix.vecMulVec_apply]; ring

private lemma sum_col_eq_mul_classMean {d C n : ℕ} (hn0 : (n : ℝ) ≠ 0)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (r : Fin d) (c : Fin C) :
    ∑ i : Fin n, H r (c, i) = (n : ℝ) * classMean H c r := by simp [classMean_apply, hn0]

theorem H_expSSBM_Ht {d n : ℕ} {p q : ℝ} (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    H * expSSBMNormAdj n p q * Hᵀ =
      (2 * (n : ℝ)) • (tildeSigmaB H - (2 * q / (p + q)) • sigmaB H) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · ext r s; simp [Matrix.mul_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [tildeSigmaB_def, Fin.sum_univ_two, sigmaB_finTwo_eq_vecMulVec]; ext r s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.transpose_apply,
    expSSBMNormAdj_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_ofNat, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_col_eq_mul_classMean hn0, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero]; field_simp [hn0, hpq]; ring

theorem expSSBMNormAdj_mul_self {n : ℕ} {p q : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0) :
    expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ =
      expSSBMNormAdj n (p ^ 2 + q ^ 2) (2 * p * q) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; rw [expSSBMNormAdj_transpose]
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, expSSBMNormAdj_apply]
  rw [show p ^ 2 + q ^ 2 + 2 * p * q = (p + q) ^ 2 by ring]
  fin_cases c₁ <;> fin_cases c₂ <;> simp <;> field_simp [hn0, hpq] <;> ring

theorem H_expSSBM_sq_Ht {d n : ℕ} {p q : ℝ} (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    H * (expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ) * Hᵀ =
      (2 * (n : ℝ)) • (tildeSigmaB H - (4 * p * q / (p + q) ^ 2) • sigmaB H) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · ext r s; simp [Matrix.mul_apply]
  have hpq2 : p ^ 2 + q ^ 2 + 2 * p * q = (p + q) ^ 2 := by ring
  rw [expSSBMNormAdj_mul_self hn hpq, H_expSSBM_Ht (hpq2.symm ▸ pow_ne_zero 2 hpq) H, hpq2]
  congr 2; congr 1; ring

private lemma expSSBMNormAdj_mul_blockAvgProj {n : ℕ} (hn : 0 < n) (p q : ℝ) :
    expSSBMNormAdj n p q * blockAvgProj 2 n = expSSBMNormAdj n p q := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, blockAvgProj_apply,
    expSSBMNormAdj_apply]; fin_cases c₁ <;> fin_cases c₂ <;> simp <;> field_simp [hn0]

theorem H_expSSBM_YtY_expSSBM_Ht {d n : ℕ} {p q : ℝ} (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    H * expSSBMNormAdj n p q * (targetMatrix 2 n)ᵀ * targetMatrix 2 n *
        (expSSBMNormAdj n p q)ᵀ * Hᵀ =
      (2 * (n : ℝ) ^ 2) • (tildeSigmaB H - (4 * p * q / (p + q) ^ 2) • sigmaB H) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · ext r s; simp [Matrix.mul_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hYtY : (targetMatrix 2 n)ᵀ * targetMatrix 2 n = (n : ℝ) • blockAvgProj 2 n := by
    rw [blockAvgProj_eq_smul_targetMatrix, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  rw [Matrix.mul_assoc H, Matrix.mul_assoc H, Matrix.mul_assoc (expSSBMNormAdj n p q), hYtY,
    Matrix.mul_smul, expSSBMNormAdj_mul_blockAvgProj hn p q, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc H (expSSBMNormAdj n p q), H_expSSBM_sq_Ht hpq H, smul_smul]
  congr 1; ring

theorem tildeSigmaT_eq_sigmaW_add_tildeSigmaB {d C n : ℕ}
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : tildeSigmaT H = sigmaW H + tildeSigmaB H := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · ext r s; simp [tildeSigmaT_def, sigmaW_def, tildeSigmaB_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext r s; simp [tildeSigmaT_def, sigmaW_def, tildeSigmaB_def, Matrix.sum_apply,
      Matrix.vecMulVec_apply, classMean_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [tildeSigmaT_def, sigmaW_def, tildeSigmaB_def]; ext r s; have hclass (c : Fin C) :
      ∑ i : Fin n, (H r (c, i) - classMean H c r) * (H s (c, i) - classMean H c s) =
        ∑ i : Fin n, H r (c, i) * H s (c, i) - (n : ℝ) * classMean H c r * classMean H c s := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_col_eq_mul_classMean hn0]; ring
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, hCol_apply, smul_eq_mul, hclass, Finset.sum_sub_distrib, Nat.cast_mul]
  field_simp [hC0, hn0]; simp [Finset.mul_sum, mul_assoc]

private lemma targetMatrix_mul_transpose {C n : ℕ} :
    targetMatrix C n * (targetMatrix C n)ᵀ = (n : ℝ) • (1 : Matrix (Fin C) (Fin C) ℝ) := by
  ext c₁ c₂; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
    targetMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul]; rw [Finset.sum_eq_single c₁ (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
  by_cases h : c₁ = c₂ <;> simp [h, eq_comm]

private lemma frobeniusSq_eq_mul_trace_tildeSigmaT {d C n : ℕ}
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    frobeniusSq H = ((C * n : ℕ) : ℝ) * (tildeSigmaT H).trace := by
  rcases Nat.eq_zero_or_pos (C * n) with h0 | hpos
  · rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp [frobeniusSq_def, tildeSigmaT_def]
  have hN0 : ((C * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [frobeniusSq_def, tildeSigmaT_def]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, hCol_apply, smul_eq_mul,
    ← Finset.mul_sum, mul_inv_cancel_left₀ hN0]; simp_rw [Fintype.sum_prod_type, sq]

theorem gufmCentralRisk_eq_trace_general {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n)
    (hlamW2 : 0 < lamW2) (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH : ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmCentralRisk Ahat lamH lamW2 H = -(2 * ((C * n : ℕ) : ℝ))⁻¹ *
          ((H * Ahat * (targetMatrix C n)ᵀ * targetMatrix C n * Ahatᵀ * Hᵀ) *
            (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * ((C * n : ℕ) : ℝ)) • 1)⁻¹).trace +
        1 / 2 + (lamH / 2) * ((C * n : ℕ) : ℝ) * (tildeSigmaT H).trace := by
  set N : ℝ := ((C * n : ℕ) : ℝ); set X := H * Ahat; set Y := targetMatrix C n
  set S := X * Xᵀ + (lamW2 * N) • 1; set W := W2Star Ahat lamW2 H
  have hN0 : N ≠ 0 := by positivity
  have hWSWt : W * X * Xᵀ * Wᵀ = Y * Xᵀ * Wᵀ - (lamW2 * N) • (W * Wᵀ) := eq_sub_of_add_eq <| by
    rw [← Matrix.smul_mul, ← Matrix.add_mul, show W * X * Xᵀ + (lamW2 * N) • W = W * S by
      simp [S, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]]
    simpa [W, X, Y, N, S, Matrix.mul_assoc, Matrix.transpose_mul] using
      congrArg (· * Wᵀ) (W2Star_normal_eq hC hn hlamW2 Ahat H)
  have hWXWt : (W * X * Yᵀ).trace = (Y * Xᵀ * Wᵀ).trace := by
    rw [← Matrix.trace_transpose]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hWXY : (W * X * Yᵀ).trace = ((X * Yᵀ * Y * Xᵀ) * S⁻¹).trace := by
    rw [show W = Y * Xᵀ * S⁻¹ by simp [W, W2Star_def, Y, X, S, N, Matrix.mul_assoc,
      Matrix.transpose_mul], Matrix.mul_assoc (Y * Xᵀ * S⁻¹) X Yᵀ, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [gufmCentralRisk_def, gufmRisk_def, frobeniusSq_eq_trace_mul_transpose,
    frobeniusSq_eq_mul_trace_tildeSigmaT, frobeniusSq_eq_trace_mul_transpose,
    show ((C * n : ℕ) : ℝ) = N from rfl, show targetMatrix C n = Y from rfl,
    show W2Star Ahat lamW2 H = W from rfl, show (W * H * Ahat - Y) * (W * H * Ahat - Y)ᵀ =
      W * X * Xᵀ * Wᵀ - W * X * Yᵀ - Y * Xᵀ * Wᵀ + Y * Yᵀ by
      simp [X, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]; abel, hWSWt]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    show (Y * Yᵀ).trace = N by simp [Y, targetMatrix_mul_transpose, N, mul_comm]]
  rw [← hWXWt, hWXY]; simp only [X, S, Matrix.transpose_mul, Matrix.mul_assoc]
  field_simp [hN0]; ring

theorem gufmCentralRisk_eq_trace_formula {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n)
    (hlamW2 : 0 < lamW2) (hpq : p + q ≠ 0) (lamH : ℝ)
    (E : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    let A0 := expSSBMNormAdj n p q; let Y := targetMatrix 2 n
    let Delta2 := H * (E * Eᵀ + E * A0 + A0 * Eᵀ) * Hᵀ
    let tildeDelta3 := H * (E * Yᵀ * Y * Eᵀ + A0 * Yᵀ * Y * Eᵀ + E * Yᵀ * Y * A0) * Hᵀ
    let J := (2 * (n : ℝ)) • (tildeSigmaB H - (4 * p * q / (p + q) ^ 2) • sigmaB H)
    gufmCentralRisk (A0 + E) lamH lamW2 H = -(2 * ((2 * n : ℕ) : ℝ))⁻¹ *
        (((n : ℝ) • J + tildeDelta3) * (J + Delta2 + (lamW2 * ((2 * n : ℕ) : ℝ)) • 1)⁻¹).trace +
      1 / 2 + (lamH / 2) * ((2 * n : ℕ) : ℝ) * (tildeSigmaT H).trace := by
  dsimp only; set A0 := expSSBMNormAdj n p q; set Y := targetMatrix 2 n
  have hA0t : A0ᵀ = A0 := expSSBMNormAdj_transpose n p q
  rw [gufmCentralRisk_eq_trace_general (C := 2) Nat.two_pos hn hlamW2 _ lamH H,
    show H * (A0 + E) * (A0 + E)ᵀ * Hᵀ = (2 * (n : ℝ)) • (tildeSigmaB H -
      (4 * p * q / (p + q) ^ 2) • sigmaB H) + H * (E * Eᵀ + E * A0 + A0 * Eᵀ) * Hᵀ by
      rw [← H_expSSBM_sq_Ht hpq H]
      simp [A0, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, hA0t, Matrix.mul_assoc]
      abel,
    show H * (A0 + E) * Yᵀ * Y * (A0 + E)ᵀ * Hᵀ = (n : ℝ) • ((2 * (n : ℝ)) • (tildeSigmaB H -
      (4 * p * q / (p + q) ^ 2) • sigmaB H)) + H * (E * Yᵀ * Y * Eᵀ + A0 * Yᵀ * Y * Eᵀ +
      E * Yᵀ * Y * A0) * Hᵀ by
      rw [smul_smul, show (n : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) ^ 2 by ring,
        ← H_expSSBM_YtY_expSSBM_Ht hpq H]
      simp [A0, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, hA0t, Matrix.mul_assoc]
      abel]

/-! ### 2. Covariance Operators and Sound `E = 0` Gradient-Flow Theorem -/

/-- Covariance matrix `J(H) = 2n (Σ̃_B(H) - (4pq/(p+q)^2) Σ_B(H))` (`camera_ready.tex:2164`). -/
noncomputable def covJ {d : ℕ} (n : ℕ) (p q : ℝ)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * (n : ℝ)) • (tildeSigmaB H - (4 * p * q / (p + q) ^ 2) • sigmaB H)

theorem covJ_def {d : ℕ} (n : ℕ) (p q : ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    covJ n p q H = (2 * (n : ℝ)) • (tildeSigmaB H - (4 * p * q / (p + q) ^ 2) • sigmaB H) := by
  unfold covJ; rfl

/-- Inverse regularized covariance `M(H) = (J(H) + λ_{W_2} N I)⁻¹` (`camera_ready.tex:2208`). -/
noncomputable def covM {d : ℕ} (n : ℕ) (p q lamW2 : ℝ)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (covJ n p q H + (lamW2 * ((2 * n : ℕ) : ℝ)) • 1)⁻¹

theorem covM_def {d : ℕ} (n : ℕ) (p q lamW2 : ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    covM n p q lamW2 H = (covJ n p q H + (lamW2 * ((2 * n : ℕ) : ℝ)) • 1)⁻¹ := by
  unfold covM; rfl

/-- Effective curvature matrix `M̃(H) = M(H) - M(H) J(H) M(H)` (`camera_ready.tex:2219`). -/
noncomputable def covMtilde {d : ℕ} (n : ℕ) (p q lamW2 : ℝ)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  covM n p q lamW2 H - covM n p q lamW2 H * covJ n p q H * covM n p q lamW2 H

theorem covMtilde_def {d : ℕ} (n : ℕ) (p q lamW2 : ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    covMtilde n p q lamW2 H =
      covM n p q lamW2 H - covM n p q lamW2 H * covJ n p q H * covM n p q lamW2 H := by
  unfold covMtilde; rfl

theorem covJ_posSemidef {d n : ℕ} {p q : ℝ} (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) : (covJ n p q H).PosSemidef := by
  have h1 : 1 - 4 * p * q / (p + q) ^ 2 = ((p - q) / (p + q)) ^ 2 := by field_simp [hpq]; ring
  rw [show covJ n p q H = (2 * (n : ℝ)) • (sigmaG H + (((p - q) / (p + q)) ^ 2) • sigmaB H) by
    rw [covJ_def, ← tildeSigmaB_sub_sigmaG_eq_sigmaB H]; ext r s
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    rw [← h1]; ring]
  exact (Matrix.PosSemidef.add (by rw [sigmaG_def]; simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (globalMean H))
    ((sigmaB_posSemidef H).smul (sq_nonneg _))).smul (by positivity)

theorem covM_posDef {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hlamW2 : 0 < lamW2) (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) : (covM n p q lamW2 H).PosDef :=
  (Matrix.PosDef.posSemidef_add (covJ_posSemidef hpq H) (Matrix.PosDef.one.smul
    (mul_pos hlamW2 (Nat.cast_pos.mpr (Nat.mul_pos Nat.two_pos hn))))).inv

theorem covMtilde_eq_smul_sq {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hlamW2 : 0 < lamW2)
    (hpq : p + q ≠ 0) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    covMtilde n p q lamW2 H =
      (lamW2 * ((2 * n : ℕ) : ℝ)) • (covM n p q lamW2 H * covM n p q lamW2 H) := by
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos Nat.two_pos hn)
  let _ := (Matrix.PosDef.posSemidef_add (covJ_posSemidef hpq H)
    (Matrix.PosDef.one.smul (mul_pos hlamW2 hN))).isUnit.invertible
  have hJM : covJ n p q H * covM n p q lamW2 H +
      (lamW2 * ((2 * n : ℕ) : ℝ)) • covM n p q lamW2 H = 1 := by
    rw [show (lamW2 * ((2 * n : ℕ) : ℝ)) • covM n p q lamW2 H = ((lamW2 * ((2 * n : ℕ) : ℝ)) •
      1) * covM n p q lamW2 H by simp, ← Matrix.add_mul, covM_def, Matrix.mul_inv_of_invertible]
  rw [covMtilde_def, show covM n p q lamW2 H - covM n p q lamW2 H * covJ n p q H *
      covM n p q lamW2 H = covM n p q lamW2 H * (1 - covJ n p q H * covM n p q lamW2 H) by
    simp [Matrix.mul_sub, Matrix.mul_assoc], sub_eq_of_eq_add' hJM.symm, Matrix.mul_smul]

theorem covMtilde_posDef {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hlamW2 : 0 < lamW2)
    (hpq : p + q ≠ 0) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    (covMtilde n p q lamW2 H).PosDef := by
  have hM := covM_posDef hn hlamW2 hpq H
  have hM2 := Matrix.PosDef.mul_conjTranspose_self (covM n p q lamW2 H)
    (Matrix.vecMul_injective_iff_isUnit.mpr hM.isUnit)
  rw [hM.isHermitian.eq] at hM2; rw [covMtilde_eq_smul_sq hn hlamW2 hpq H]
  exact hM2.smul (mul_pos hlamW2 (Nat.cast_pos.mpr (Nat.mul_pos Nat.two_pos hn)))

theorem covMtilde_isHermitian {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hlamW2 : 0 < lamW2)
    (hpq : p + q ≠ 0) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    (covMtilde n p q lamW2 H).IsHermitian := (covMtilde_posDef hn hlamW2 hpq H).isHermitian

section FrobeniusGradient

open scoped Matrix.Norms.Frobenius

private lemma frobenius_smul_eq {m k : Type*} [Fintype m] [Fintype k] (c : ℝ) (M : Matrix m k ℝ) :
    let nsp : NormedSpace ℝ (Matrix m k ℝ) := Matrix.frobeniusInnerProductSpace.toNormedSpace
    @HSMul.hSMul _ _ _ (@instHSMul _ _ nsp.toModule.toDistribMulAction.toMulAction.toSMul) c M =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ Matrix.smul) c M := by
  intro _; refine ext_inner_right ℝ fun B ↦ ?_
  exact (@inner_smul_left ℝ _ _ Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace M B c).trans (Matrix.frobenius_inner_smul_left c M B).symm

private lemma frobenius_norm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, ← frobeniusSq_eq_norm_sq, ← frobeniusSq_eq_norm_sq, ← frobeniusSq_eq_norm_sq,
    frobeniusSq_def, frobeniusSq_def, frobeniusSq_def]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    simpa [Matrix.mul_apply] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l ↦ A i l) (fun l ↦ B l j)).trans_eq ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

private lemma frobenius_norm_mul3_le {m k l n : Type*} [Fintype m] [Fintype k] [Fintype l]
    [Fintype n] (A : Matrix m k ℝ) (B : Matrix k l ℝ) (C : Matrix l n ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := (frobenius_norm_mul_le (A * B) C).trans
  (mul_le_mul_of_nonneg_right (frobenius_norm_mul_le A B) (norm_nonneg C))

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← frobeniusSq_eq_norm_sq, ← frobeniusSq_eq_norm_sq, frobeniusSq_def, frobeniusSq_def,
    Finset.sum_comm]; simp

private noncomputable def invDerivCLM {d : ℕ} (X₀ : Matrix (Fin d) (Fin d) ℝ) :=
  IsBoundedLinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Matrix (Fin d) (Fin d) ℝ)
    (F := Matrix (Fin d) (Fin d) ℝ) (fun dX ↦ -X₀⁻¹ * dX * X₀⁻¹)
    ⟨⟨fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul],
      fun _ _ ↦ by simp [Matrix.mul_assoc]⟩, ⟨‖X₀⁻¹‖ ^ 2 + 1, by positivity, fun dX ↦ by
      have h := frobenius_norm_mul3_le (-X₀⁻¹) dX X₀⁻¹; rw [norm_neg] at h
      linarith [h, show ‖X₀⁻¹‖ * ‖dX‖ * ‖X₀⁻¹‖ = ‖X₀⁻¹‖ ^ 2 * ‖dX‖ by ring, norm_nonneg dX]⟩⟩

@[simp]
private lemma invDerivCLM_apply {d : ℕ} (X₀ dX : Matrix (Fin d) (Fin d) ℝ) :
    invDerivCLM X₀ dX = -X₀⁻¹ * dX * X₀⁻¹ := rfl

private lemma hasFDerivAt_matrix_inv {d : ℕ} {X₀ : Matrix (Fin d) (Fin d) ℝ} (hX₀ : IsUnit X₀) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X⁻¹) (invDerivCLM X₀) X₀ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hadd : Filter.Tendsto (fun dX : Matrix (Fin d) (Fin d) ℝ ↦ X₀ + dX) (𝓝 0) (𝓝 X₀) := by
    simpa using (continuousAt_id.const_add X₀ (x := (0 : Matrix (Fin d) (Fin d) ℝ))).tendsto
  have hca : ContinuousAt Inv.inv X₀ := continuousAt_matrix_inv X₀ <| by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det X₀).mp hX₀).ne_zero
  have hcont : Filter.Tendsto (fun dX ↦ ‖(X₀ + dX)⁻¹ - X₀⁻¹‖ * ‖X₀⁻¹‖) (𝓝 0) (𝓝 0) := by
    simpa using (((hca.tendsto.comp hadd).sub_const X₀⁻¹).norm).mul_const ‖X₀⁻¹‖
  have hopen : IsOpen {X : Matrix (Fin d) (Fin d) ℝ | IsUnit X} := by
    simpa [Matrix.isUnit_iff_isUnit_det] using isOpen_ne.preimage continuous_id.matrix_det
  filter_upwards [hadd.eventually (hopen.mem_nhds hX₀),
    (Metric.tendsto_nhds.mp hcont) c hc] with dX hunit hc_bd
  let _ := hunit.invertible; let _ := hX₀.invertible
  have hid : (X₀ + dX)⁻¹ - X₀⁻¹ - (-X₀⁻¹ * dX * X₀⁻¹) = ((X₀ + dX)⁻¹ - X₀⁻¹) * (-dX) * X₀⁻¹ := by
    have haux : (X₀ + dX)⁻¹ * (-dX) * X₀⁻¹ = (X₀ + dX)⁻¹ - X₀⁻¹ := by
      rw [show -dX = X₀ - (X₀ + dX) by abel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_inv_of_invertible X₀, Matrix.mul_one, Matrix.inv_mul_of_invertible,
        Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.sub_mul, haux]; simp only [Matrix.mul_neg, Matrix.neg_mul]
  change ‖(X₀ + dX)⁻¹ - X₀⁻¹ - (-X₀⁻¹ * dX * X₀⁻¹)‖ ≤ c * ‖dX‖; rw [hid]
  refine (frobenius_norm_mul3_le _ (-dX) X₀⁻¹).trans ?_; rw [norm_neg, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hc_bd.le

private noncomputable def mulRightCLM (d : ℕ) {k n : Type*} [Fintype k] [Fintype n]
    (A : Matrix k n ℝ) :=
  IsBoundedLinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Matrix (Fin d) k ℝ)
    (F := Matrix (Fin d) n ℝ) (fun Z ↦ Z * A)
    ⟨⟨fun _ _ ↦ Matrix.add_mul _ _ _, fun _ _ ↦ Matrix.smul_mul _ _ _⟩,
      ⟨‖A‖ + 1, by positivity, fun Z ↦ by linarith [frobenius_norm_mul_le Z A, norm_nonneg Z]⟩⟩

@[simp]
private lemma mulRightCLM_apply (d : ℕ) {k n : Type*} [Fintype k] [Fintype n]
    (A : Matrix k n ℝ) (Z : Matrix (Fin d) k ℝ) : mulRightCLM d A Z = Z * A := rfl

private lemma isBoundedBilinearMap_matrix_mul_transpose (m k : Type*) [Fintype m] [Fintype k] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m k ℝ × Matrix m k ℝ ↦ p.1 * p.2ᵀ) where
  add_left _ _ _ := Matrix.add_mul _ _ _
  smul_left _ _ _ := Matrix.smul_mul _ _ _
  add_right _ _ _ := by rw [Matrix.transpose_add, Matrix.mul_add]
  smul_right _ _ _ := by rw [Matrix.transpose_smul, Matrix.mul_smul]
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    simpa [one_mul, frobenius_norm_transpose] using frobenius_norm_mul_le A Bᵀ⟩

private lemma isBoundedBilinearMap_matrix_trace_mul (d : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ (p.1 * p.2).trace) where
  add_left _ _ _ := by rw [Matrix.add_mul, Matrix.trace_add]
  smul_left _ _ _ := by rw [Matrix.smul_mul, Matrix.trace_smul]
  add_right _ _ _ := by rw [Matrix.mul_add, Matrix.trace_add]
  smul_right _ _ _ := by rw [Matrix.mul_smul, Matrix.trace_smul]
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    have h : (A * B).trace = ⟪Aᵀ, B⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [one_mul, h, Real.norm_eq_abs, ← frobenius_norm_transpose A]
    exact abs_real_inner_le_norm Aᵀ B⟩

private lemma hasFDerivAt_mul_self_transpose {d : ℕ} {k m : Type*} [Fintype k] [Fintype m]
    (A : Matrix k m ℝ) (H : Matrix (Fin d) k ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin d) k ℝ ↦ Z * A * Aᵀ * Zᵀ)
      (((isBoundedBilinearMap_matrix_mul_transpose (Fin d) m).deriv
        (H * A, H * A)).comp ((mulRightCLM d A).prod (mulRightCLM d A))) H := by
  have h := ((isBoundedBilinearMap_matrix_mul_transpose (Fin d) m).hasFDerivAt
    (H * A, H * A)).comp H (((mulRightCLM d A).hasFDerivAt (x := H)).prodMk
      ((mulRightCLM d A).hasFDerivAt (x := H)))
  have heq : (fun Z : Matrix (Fin d) k ℝ ↦ mulRightCLM d A Z * (mulRightCLM d A Z)ᵀ) =
      fun Z ↦ Z * A * Aᵀ * Zᵀ := by funext Z; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  change HasFDerivAt (fun Z ↦ mulRightCLM d A Z * (mulRightCLM d A Z)ᵀ) _ H at h; rwa [heq] at h

theorem hasGradientAt_gufmCentralRisk {d C n : ℕ} {lamW2 : ℝ} (hC : 0 < C) (hn : 0 < n)
    (hlamW2 : 0 < lamW2) (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH : ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    let N : ℝ := ((C * n : ℕ) : ℝ)
    let M : Matrix (Fin d) (Fin d) ℝ := (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * N) • 1)⁻¹
    let P : Matrix (Fin d) (Fin d) ℝ :=
      H * Ahat * (targetMatrix C n)ᵀ * targetMatrix C n * Ahatᵀ * Hᵀ
    HasGradientAt (gufmCentralRisk Ahat lamH lamW2)
      (-N⁻¹ • (M * (H * Ahat * (targetMatrix C n)ᵀ * targetMatrix C n * Ahatᵀ) -
        M * P * M * (H * Ahat * Ahatᵀ)) + lamH • H) H := by
  dsimp only; set N : ℝ := ((C * n : ℕ) : ℝ); set Y := targetMatrix C n
  have hN0 : N ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hC hn)).ne'
  have hM_deriv := (hasFDerivAt_matrix_inv (W2Star_isUnit_inv hC hn hlamW2 Ahat H)).comp H
    ((hasFDerivAt_mul_self_transpose Ahat H).add_const ((lamW2 * N) • 1))
  have hP_eq : (fun Z : Matrix (Fin d) (Fin C × Fin n) ℝ ↦ Z * Ahat * Yᵀ * Y * Ahatᵀ * Zᵀ) =
      fun Z ↦ Z * (Ahat * Yᵀ) * (Ahat * Yᵀ)ᵀ * Zᵀ := by
    funext Z; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have htr_deriv := ((isBoundedBilinearMap_matrix_trace_mul d).hasFDerivAt
    (H * Ahat * Yᵀ * Y * Ahatᵀ * Hᵀ, (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * N) • 1)⁻¹)).comp H
    ((hP_eq ▸ hasFDerivAt_mul_self_transpose (Ahat * Yᵀ) H).prodMk hM_deriv)
  have hrisk_eq : gufmCentralRisk (d := d) Ahat lamH lamW2 = fun Z ↦
      -(2 * N)⁻¹ * ((Z * Ahat * Yᵀ * Y * Ahatᵀ * Zᵀ) *
        (Z * Ahat * Ahatᵀ * Zᵀ + (lamW2 * N) • 1)⁻¹).trace + (lamH / 2 * ‖Z‖ ^ 2 + 1 / 2) := by
    funext Z; rw [gufmCentralRisk_eq_trace_general hC hn hlamW2 Ahat lamH Z, mul_assoc (lamH / 2),
      ← frobeniusSq_eq_mul_trace_tildeSigmaT Z, frobeniusSq_eq_norm_sq Z]
    simp only [Y, N, Matrix.mul_assoc]; ring
  rw [hrisk_eq]; refine hasGradientAt_iff_isLittleO_nhds_zero.mpr
    (((hasFDerivAt_iff_isLittleO_nhds_zero.mp (htr_deriv.const_mul (-(2 * N)⁻¹))).add
      (hasGradientAt_iff_isLittleO_nhds_zero.mp
        (TauCeti.hasGradientAt_mul_norm_sq_add lamH (1 / 2) H))).congr_left ?_)
  intro dH; set M := (H * Ahat * Ahatᵀ * Hᵀ + (lamW2 * N) • 1)⁻¹
  set P := H * Ahat * Yᵀ * Y * Ahatᵀ * Hᵀ
  have hM_symm : Mᵀ = M := by dsimp [M]; simp [Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul, Matrix.mul_assoc]
  have hcyc (S : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
      (hSt : Sᵀ = S) (hKt : Kᵀ = K) : (H * K * dHᵀ * S).trace = (K * Hᵀ * S * dH).trace ∧
        (dH * K * Hᵀ * S).trace = (K * Hᵀ * S * dH).trace := ⟨by
    rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      hSt, hKt, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S]; simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm dH]
    simp only [Matrix.mul_assoc], by
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm dH]; simp [Matrix.mul_assoc]⟩
  have hlin_tr : -(2 * N)⁻¹ * ((P * (-M * ((H * (Ahat * (Ahatᵀ * dHᵀ)) +
        dH * (Ahat * (Ahatᵀ * Hᵀ))) * M))).trace + ((H * (Ahat * (Yᵀ * (Y * (Ahatᵀ * dHᵀ)))) +
        dH * (Ahat * (Yᵀ * (Y * (Ahatᵀ * Hᵀ))))) * M).trace) =
      ⟪-N⁻¹ • (M * (H * Ahat * Yᵀ * Y * Ahatᵀ) - M * P * M * (H * Ahat * Ahatᵀ)), dH⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM_symm, hP_symm, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, smul_eq_mul, Matrix.mul_assoc]
    obtain ⟨h1a, h1b⟩ := hcyc M (Ahat * Yᵀ * Y * Ahatᵀ) hM_symm
      (by simp [Matrix.transpose_mul, Matrix.mul_assoc])
    obtain ⟨h2a, h2b⟩ := hcyc (M * P * M) (Ahat * Ahatᵀ)
      (by simp [Matrix.transpose_mul, hM_symm, hP_symm, Matrix.mul_assoc])
      (by simp [Matrix.transpose_mul]); have hMP (Z : Matrix (Fin d) (Fin d) ℝ) :
        (P * (M * (Z * M))).trace = (Z * (M * P * M)).trace := by
      rw [Matrix.trace_mul_comm P, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm M]
      simp only [Matrix.mul_assoc]
    have hMPa := hMP (H * (Ahat * (Ahatᵀ * dHᵀ))); have hMPb := hMP (dH * (Ahat * (Ahatᵀ * Hᵀ)))
    simp only [Matrix.mul_assoc] at h1a h1b h2a h2b hMPa hMPb
    rw [hMPa, hMPb, h1a, h1b, h2a, h2b]; field_simp [hN0]; ring
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, invDerivCLM_apply, mulRightCLM_apply, smul_eq_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Function.comp_apply, Matrix.mul_assoc]
  rw [inner_add_left]; simp only [M, P, N, Matrix.mul_assoc] at hlin_tr ⊢
  rw [hlin_tr, frobenius_smul_eq lamH H]; ring

theorem gradient_gufmCentralRisk_E_zero {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (hlamW2 : 0 < lamW2) (lamH : ℝ) (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) :
    ∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) H =
      -(1 / 2 : ℝ) •
          (covMtilde n p q lamW2 H * (H * (expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ))) +
        lamH • H := by
  rw [(hasGradientAt_gufmCentralRisk (C := 2) Nat.two_pos hn hlamW2
    (expSSBMNormAdj n p q) lamH H).gradient]
  set A0 := expSSBMNormAdj n p q; set Y := targetMatrix 2 n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hJ : H * A0 * A0ᵀ * Hᵀ = covJ n p q H := by
    simpa [A0, Matrix.mul_assoc] using (H_expSSBM_sq_Ht hpq H).trans (covJ_def n p q H).symm
  have hP : H * A0 * Yᵀ * Y * A0ᵀ * Hᵀ = (n : ℝ) • covJ n p q H := by
    simpa [A0, Y, Matrix.mul_assoc, covJ_def, smul_smul, show (n : ℝ) * (2 * (n : ℝ)) =
      2 * (n : ℝ) ^ 2 by ring] using H_expSSBM_YtY_expSSBM_Ht hpq H
  have hAA : H * A0 * Yᵀ * Y * A0ᵀ = (n : ℝ) • (H * (A0 * A0ᵀ)) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Yᵀ, show Yᵀ * Y = (n : ℝ) •
      blockAvgProj 2 n by rw [blockAvgProj_eq_smul_targetMatrix, smul_smul, mul_inv_cancel₀ hn0,
      one_smul], Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc A0,
      expSSBMNormAdj_mul_blockAvgProj hn p q]
  rw [hP, show (H * A0 * A0ᵀ * Hᵀ + (lamW2 * ((2 * n : ℕ) : ℝ)) • 1)⁻¹ = covM n p q lamW2 H by
    rw [hJ, covM_def], hAA]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, covMtilde_def,
    Matrix.sub_mul, Matrix.mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  rw [show -(2 * (n : ℝ))⁻¹ * (n : ℝ) = -(1 / 2 : ℝ) by field_simp [hn0]]

private lemma H_expSSBM_sq_col {d n : ℕ} {p q : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (H : Matrix (Fin d) (Fin 2 × Fin n) ℝ) (c : Fin 2) (j : Fin n) :
    hCol (H * (expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ)) c j =
      ((p - q) / (p + q)) ^ 2 • classMean H c + (4 * p * q / (p + q) ^ 2) • globalMean H := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [expSSBMNormAdj_mul_self hn hpq]; ext r
  simp only [hCol_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    expSSBMNormAdj_apply, ← Finset.sum_mul, sum_col_eq_mul_classMean hn0, show p ^ 2 + q ^ 2 +
    2 * p * q = (p + q) ^ 2 by ring, Pi.add_apply, Pi.smul_apply, smul_eq_mul, globalMean_finTwo]
  fin_cases c <;> simp <;> field_simp [hn0, hpq] <;> ring

private noncomputable def entryCLM {d C n : ℕ} (r : Fin d) (v : Fin C × Fin n) :
    Matrix (Fin d) (Fin C × Fin n) ℝ →L[ℝ] ℝ :=
  IsBoundedLinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Matrix (Fin d) (Fin C × Fin n) ℝ)
    (F := ℝ) (fun M ↦ M r v)
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun M ↦ by
      rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M r v⟩⟩

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * f') t := by
  simp_rw [sq]; exact (hf.mul hf).congr_deriv (by ring)

private lemma hasDerivAt_classMean {d C n : ℕ} {H : ℝ → Matrix (Fin d) (Fin C × Fin n) ℝ}
    {V : Matrix (Fin d) (Fin C × Fin n) ℝ} {t : ℝ} (hH : HasDerivAt H V t) (c : Fin C)
    (r : Fin d) : HasDerivAt (fun s ↦ classMean (H s) c r) (classMean V c r) t := by
  simp_rw [classMean_apply]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (entryCLM r (c, i)).hasFDerivAt.comp_hasDerivAt t hH).const_mul (n : ℝ)⁻¹

private lemma neg_grad_E_zero_apply {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (hlamW2 : 0 < lamW2) (lamH : ℝ) (Ht : Matrix (Fin d) (Fin 2 × Fin n) ℝ)
    (c : Fin 2) (i : Fin n) (r : Fin d) :
    (-∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) Ht) r (c, i) =
      (1 / 2 : ℝ) * (covMtilde n p q lamW2 Ht *ᵥ (((p - q) / (p + q)) ^ 2 • classMean Ht c +
        (4 * p * q / (p + q) ^ 2) • globalMean Ht)) r - lamH * Ht r (c, i) := by
  have hV : -∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) Ht = (1 / 2 : ℝ) •
      (covMtilde n p q lamW2 Ht * (Ht * (expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ))) -
      lamH • Ht := by
    simp only [gradient_gufmCentralRisk_E_zero hn hpq hlamW2 lamH Ht, neg_add, neg_smul, neg_neg]
    abel
  have hM_col : (covMtilde n p q lamW2 Ht *
      (Ht * (expSSBMNormAdj n p q * (expSSBMNormAdj n p q)ᵀ))) r (c, i) =
      (covMtilde n p q lamW2 Ht *ᵥ (((p - q) / (p + q)) ^ 2 • classMean Ht c +
        (4 * p * q / (p + q) ^ 2) • globalMean Ht)) r := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mulVec, dotProduct, ← H_expSSBM_sq_col hn hpq Ht c i,
      hCol_apply]
  rw [hV]; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hM_col]

private lemma classMean_neg_grad_E_zero {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (hlamW2 : 0 < lamW2) (lamH : ℝ) (Ht : Matrix (Fin d) (Fin 2 × Fin n) ℝ) (c : Fin 2)
    (r : Fin d) :
    let V := -∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) Ht
    classMean V c r = (1 / 2 : ℝ) * (covMtilde n p q lamW2 Ht *ᵥ
      (((p - q) / (p + q)) ^ 2 • classMean Ht c + (4 * p * q / (p + q) ^ 2) • globalMean Ht)) r -
      lamH * classMean Ht c r := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; dsimp only; rw [classMean_apply]
  simp only [neg_grad_E_zero_apply hn hpq hlamW2 lamH Ht, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_col_eq_mul_classMean hn0]; field_simp [hn0]

private lemma trace_mul_vecMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (A * Matrix.vecMulVec u u).trace = u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem hasDerivAt_trace_sigmaW_E_zero {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (hlamW2 : 0 < lamW2) (lamH t : ℝ) {H : ℝ → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hH : HasDerivAt H (-∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) (H t)) t) :
    HasDerivAt (fun s ↦ (sigmaW (H s)).trace) (-2 * lamH * (sigmaW (H t)).trace) t := by
  set V := -∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) (H t)
  have h_eq : (fun s ↦ (sigmaW (H s)).trace) = fun s ↦ ((2 * n : ℕ) : ℝ)⁻¹ *
      ∑ r : Fin d, ∑ c : Fin 2, ∑ i : Fin n, (H s r (c, i) - classMean (H s) c r) ^ 2 := by
    funext s; rw [sigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply, hCol_apply, smul_eq_mul,
      ← Finset.mul_sum, sq]
  have he (r : Fin d) (c : Fin 2) (i : Fin n) :
      HasDerivAt (fun s ↦ H s r (c, i)) (V r (c, i)) t :=
    (entryCLM r (c, i)).hasFDerivAt.comp_hasDerivAt t hH
  have htot := (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ HasDerivAt.fun_sum
    (u := Finset.univ) fun c _ ↦ HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_sq ((he r c i).fun_sub (hasDerivAt_classMean hH c r))).const_mul
    ((2 * n : ℕ) : ℝ)⁻¹
  rw [← h_eq] at htot; refine htot.congr_deriv ?_
  have hV_const (c : Fin 2) (i : Fin n) (r : Fin d) :
      V r (c, i) - classMean V c r = -lamH * (H t r (c, i) - classMean (H t) c r) := by
    rw [show V r (c, i) = _ from neg_grad_E_zero_apply hn hpq hlamW2 lamH (H t) c i r,
      show classMean V c r = _ from classMean_neg_grad_E_zero hn hpq hlamW2 lamH (H t) c r]; ring
  rw [sigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply, hCol_apply, smul_eq_mul,
    ← Finset.mul_sum]
  change ((2 * n : ℕ) : ℝ)⁻¹ * ∑ r : Fin d, ∑ c : Fin 2, ∑ i : Fin n,
      2 * (H t r (c, i) - classMean (H t) c r) * (V r (c, i) - classMean V c r) = _
  simp_rw [hV_const, show ∀ x : ℝ, 2 * x * (-lamH * x) = (-2 * lamH) * (x * x) by
    intro; ring, ← Finset.mul_sum]; ring

theorem hasDerivAt_trace_sigmaB_E_zero {d n : ℕ} {p q lamW2 : ℝ} (hn : 0 < n) (hpq : p + q ≠ 0)
    (hlamW2 : 0 < lamW2) (lamH t : ℝ) {H : ℝ → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hH : HasDerivAt H (-∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) (H t)) t) :
    HasDerivAt (fun s ↦ (sigmaB (H s)).trace)
      (((((p - q) / (p + q)) ^ 2 • covMtilde n p q lamW2 (H t) - (2 * lamH) • 1) *
        sigmaB (H t)).trace) t := by
  have h_eq : (fun s ↦ (sigmaB (H s)).trace) = fun s ↦
      (4 : ℝ)⁻¹ * ∑ r : Fin d, (classMean (H s) 0 r - classMean (H s) 1 r) ^ 2 := by
    funext s; rw [sigmaB_finTwo_eq_vecMulVec]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq, Finset.mul_sum]
  have htot := (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
    hasDerivAt_sq ((hasDerivAt_classMean hH 0 r).fun_sub
      (hasDerivAt_classMean hH 1 r))).const_mul (4 : ℝ)⁻¹
  rw [← h_eq] at htot; refine htot.congr_deriv ?_
  set V := -∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) (H t)
  set u : Fin d → ℝ := classMean (H t) 0 - classMean (H t) 1
  set c : ℝ := ((p - q) / (p + q)) ^ 2; set M := covMtilde n p q lamW2 (H t)
  have hdiffV (r : Fin d) :
      classMean V 0 r - classMean V 1 r = (1 / 2 : ℝ) * c * (M *ᵥ u) r - lamH * u r := by
    rw [show classMean V 0 r = _ from classMean_neg_grad_E_zero hn hpq hlamW2 lamH (H t) 0 r,
      show classMean V 1 r = _ from classMean_neg_grad_E_zero hn hpq hlamW2 lamH (H t) 1 r]
    have hmv : M *ᵥ (c • classMean (H t) 0 + (4 * p * q / (p + q) ^ 2) • globalMean (H t)) -
        M *ᵥ (c • classMean (H t) 1 + (4 * p * q / (p + q) ^ 2) • globalMean (H t)) =
        c • (M *ᵥ u) := by
      rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]; congr 1; ext k; simp [u]; ring
    have hr := congrFun hmv r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr
    dsimp only [M, c] at hr ⊢; change _ - _ = _; rw [mul_assoc (1 / 2 : ℝ), ← hr]
    rw [show u r = classMean (H t) 0 r - classMean (H t) 1 r from rfl]; ring
  rw [sigmaB_finTwo_eq_vecMulVec, Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_smul]; simp only [smul_eq_mul]; dsimp only [M, c] at hdiffV
  change (4 : ℝ)⁻¹ * ∑ r : Fin d, 2 * u r * (classMean V 0 r - classMean V 1 r) = (4 : ℝ)⁻¹ *
    (((p - q) / (p + q)) ^ 2 * (u ⬝ᵥ (covMtilde n p q lamW2 (H t) *ᵥ u)) - 2 * lamH * (u ⬝ᵥ u))
  simp only [hdiffV, dotProduct, Matrix.mulVec]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem sound_grad_flow_E_zero_evolution {d n : ℕ} [NeZero d] {p q lamW2 lamH : ℝ} (hn : 0 < n)
    (hpq_pos : 0 < p + q) (_hpq_ne : p ≠ q) (hlamW2 : 0 < lamW2) (hlamH : 0 < lamH)
    {t : ℝ} {H : ℝ → Matrix (Fin d) (Fin 2 × Fin n) ℝ}
    (hH : HasDerivAt H (-∇ (gufmCentralRisk (expSSBMNormAdj n p q) lamH lamW2) (H t)) t)
    (hbound : 2 * lamH < ((p - q) / (p + q)) ^ 2 *
      (covMtilde_isHermitian hn hlamW2 hpq_pos.ne' (H t)).eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hW : sigmaW (H t) ≠ 0) (hB : sigmaB (H t) ≠ 0) :
    deriv (fun s ↦ (sigmaW (H s)).trace) t < 0 ∧ 0 < deriv (fun s ↦ (sigmaB (H s)).trace) t ∧
      deriv (fun s ↦ nc1Tilde (H s)) t < 0 := by
  have hdW := hasDerivAt_trace_sigmaW_E_zero hn hpq_pos.ne' hlamW2 lamH t hH
  have hdB := hasDerivAt_trace_sigmaB_E_zero hn hpq_pos.ne' hlamW2 lamH t hH
  have hpos {M : Matrix (Fin d) (Fin d) ℝ} (h0 : M ≠ 0) (hp : M.PosSemidef) : 0 < M.trace :=
    lt_of_le_of_ne hp.trace_nonneg (Ne.symm fun h ↦ h0 (hp.trace_eq_zero_iff.mp h))
  have htrW_pos := hpos hW (sigmaW_posSemidef (H t))
  have htrB_pos := hpos hB (sigmaB_posSemidef (H t))
  have hW_neg : deriv (fun s ↦ (sigmaW (H s)).trace) t < 0 := by rw [hdW.deriv]; nlinarith
  have hB_pos : 0 < deriv (fun s ↦ (sigmaB (H s)).trace) t := by
    rw [hdB.deriv]; set u : Fin d → ℝ := classMean (H t) 0 - classMean (H t) 1
    have hu_ne : u ≠ 0 := fun hu ↦ hB (by
      rw [sigmaB_finTwo_eq_vecMulVec]; change (4 : ℝ)⁻¹ • Matrix.vecMulVec u u = 0; rw [hu]; simp)
    let ue : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm u
    have hue_ne : ue ≠ 0 := fun h ↦
      hu_ne ((EuclideanSpace.equiv (Fin d) ℝ).symm.injective (by simpa [ue] using h))
    have hM := covMtilde_isHermitian hn hlamW2 hpq_pos.ne' (H t)
    have hinner : ⟪ue, (covMtilde n p q lamW2 (H t)).toEuclideanLin ue⟫_ℝ =
        u ⬝ᵥ (covMtilde n p q lamW2 (H t) *ᵥ u) := by
      simp [ue, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm]
    have hnorm_sq : ‖ue‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [ue, dotProduct, sq]
    have hquad_lt : 2 * lamH * (u ⬝ᵥ u) <
        ((p - q) / (p + q)) ^ 2 * (u ⬝ᵥ (covMtilde n p q lamW2 (H t) *ᵥ u)) := by
      rw [← hnorm_sq, ← hinner]
      linarith [mul_lt_mul_of_pos_right hbound (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hue_ne)),
        mul_le_mul_of_nonneg_left (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin ue)
          (sq_nonneg ((p - q) / (p + q)))]
    rw [sigmaB_finTwo_eq_vecMulVec, Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec,
      Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; change 0 < (4 : ℝ)⁻¹ * (((p - q) / (p + q)) ^ 2 *
      (u ⬝ᵥ (covMtilde n p q lamW2 (H t) *ᵥ u)) - 2 * lamH * (u ⬝ᵥ u)); linarith
  have hnc_neg : deriv (fun s ↦ nc1Tilde (H s)) t < 0 := by
    simp_rw [nc1Tilde_def]; rw [(hdW.fun_div hdB htrB_pos.ne').deriv, ← hdW.deriv, ← hdB.deriv]
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos htrB_pos)
  exact ⟨hW_neg, hB_pos, hnc_neg⟩

end FrobeniusGradient

/-! ### 3. Concrete Perturbation `E₁`, `d = 1` Gradient, and Global Lipschitzness -/

/-- Explicit `1 × 4` feature matrix `[[a, b, c, d]]` indexed by `Fin 1` and `Fin 2 × Fin 2`. -/
def mkRow4 (a b c d : ℝ) : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun _ p ↦ if p.1 = 0 then (if p.2 = 0 then a else b) else (if p.2 = 0 then c else d)

@[simp]
theorem mkRow4_apply (a b c d : ℝ) (r : Fin 1) (c' i : Fin 2) : mkRow4 a b c d r (c', i) =
    if c' = 0 then (if i = 0 then a else b) else (if i = 0 then c else d) := by
  unfold mkRow4; rfl

/-- Symmetric traceless perturbation `E₁ = [[1,0,-1,0],[0,-1,0,1],[-1,0,1,0],[0,1,0,-1]]`. -/
def pertE1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.of fun (c₁, i₁) (c₂, i₂) ↦
  if i₁ = i₂ then (if c₁ = c₂ then (if i₁ = 0 then 1 else -1) else (if i₁ = 0 then -1 else 1))
  else 0

@[simp]
theorem pertE1_apply (c₁ i₁ c₂ i₂ : Fin 2) : pertE1 (c₁, i₁) (c₂, i₂) = if i₁ = i₂ then
    (if c₁ = c₂ then (if i₁ = 0 then 1 else -1) else (if i₁ = 0 then -1 else 1)) else 0 := by
  unfold pertE1; rfl

theorem pertE1_transpose : pertE1ᵀ = pertE1 := by
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩; fin_cases c₁ <;> fin_cases i₁ <;> fin_cases c₂ <;> fin_cases i₂ <;> simp

theorem frobeniusSq_pertE1 : frobeniusSq pertE1 = 8 := by
  rw [frobeniusSq_def]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pertE1_apply]
  norm_num

private lemma pertE1_mulVec_apply (v : Fin 2 × Fin 2 → ℝ) :
    (pertE1 *ᵥ v) (0, 0) = v (0, 0) - v (1, 0) ∧ (pertE1 *ᵥ v) (0, 1) = -v (0, 1) + v (1, 1) ∧
    (pertE1 *ᵥ v) (1, 0) = -v (0, 0) + v (1, 0) ∧ (pertE1 *ᵥ v) (1, 1) = v (0, 1) - v (1, 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pertE1_apply]
  refine ⟨by simp; ring, by simp, by simp, by simp; ring⟩

section L2OpNormBound

open scoped Matrix.Norms.L2Operator

/-- Spectral (`L²` operator) norm bounds `1 ≤ ‖E₁‖_{op} ≤ 2`. -/
theorem l2Op_norm_pertE1_bounds : 1 ≤ ‖pertE1‖ ∧ ‖pertE1‖ ≤ 2 := by
  refine ⟨by simpa using Matrix.norm_apply_le_l2_opNorm pertE1 (0, 0) (0, 0), ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases pertE1_mulVec_apply x.ofLp with ⟨h00, h01, h10, h11⟩; rw [h00, h01, h10, h11]
  nlinarith [sq_nonneg (x.ofLp (0, 0) + x.ofLp (1, 0)), sq_nonneg (x.ofLp (0, 1) + x.ofLp (1, 1))]

/-- Spectral (`L²` operator) norm bounds for `ε • E₁` (`0 < ε`). -/
theorem l2Op_norm_smul_pertE1_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < ‖ε • pertE1‖ ∧ ‖ε • pertE1‖ ≤ 2 * ε := by
  have hsm : ‖ε • pertE1‖ = ε * ‖pertE1‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
  obtain ⟨h1, h2⟩ := l2Op_norm_pertE1_bounds
  exact ⟨hsm ▸ mul_pos hε (by linarith), hsm ▸ by nlinarith⟩

end L2OpNormBound

section PerturbationDisproofs

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm bounds `0 < ‖E₁‖_F < 3`. -/
theorem frobenius_norm_pertE1_bounds : 0 < ‖pertE1‖ ∧ ‖pertE1‖ < 3 := by
  have h8 : ‖pertE1‖ ^ 2 = 8 := by rw [← frobeniusSq_eq_norm_sq, frobeniusSq_pertE1]
  exact ⟨lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at h8; norm_num at h8,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h8]; norm_num)⟩

/-- Closed-form gradient of `gufmCentralRisk Ahat lamH 1` for `d = 1`, `C = 2`, `n = 2`. -/
theorem grad_gufmCentralRisk_d1_eq (Ahat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (lamH : ℝ) (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    let s : ℝ := ‖H * Ahat‖ ^ 2 + 4; let p : ℝ := ‖H * Ahat * (targetMatrix 2 2)ᵀ‖ ^ 2
    ∇ (gufmCentralRisk Ahat lamH 1) H =
      -(4 * s)⁻¹ • (H * Ahat * (targetMatrix 2 2)ᵀ * targetMatrix 2 2 * Ahatᵀ) +
        (p / (4 * s ^ 2)) • (H * Ahat * Ahatᵀ) + lamH • H := by
  dsimp only; set X := H * Ahat; set Y := targetMatrix 2 2
  set s : ℝ := ‖X‖ ^ 2 + 4; set p : ℝ := ‖X * Yᵀ‖ ^ 2; have hs : 0 < s := by positivity
  have h1x1 {ι : Type} [Fintype ι] (M : Matrix (Fin 1) ι ℝ) :
      M * Mᵀ = ‖M‖ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.trace, Fin.sum_univ_one] using
      (frobeniusSq_eq_trace_mul_transpose M).symm.trans (frobeniusSq_eq_norm_sq M)
  have hS : H * Ahat * Ahatᵀ * Hᵀ + (1 * ((2 * 2 : ℕ) : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      s • 1 := by
    rw [show H * Ahat * Ahatᵀ * Hᵀ = X * Xᵀ by simp [X, Matrix.transpose_mul, Matrix.mul_assoc],
      h1x1 X]; ext i j; simp [s, add_mul]
  have hMinv : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = s⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [hs.ne'])
  have hP : H * Ahat * Yᵀ * Y * Ahatᵀ * Hᵀ = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show H * Ahat * Yᵀ * Y * Ahatᵀ * Hᵀ = (X * Yᵀ) * (X * Yᵀ)ᵀ
      by simp [X, Matrix.transpose_mul, Matrix.mul_assoc], h1x1 (X * Yᵀ)]
  rw [(hasGradientAt_gufmCentralRisk (d := 1) (C := 2) (n := 2) Nat.two_pos Nat.two_pos
    zero_lt_one Ahat lamH H).gradient, hS, hMinv, hP]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul, X, Matrix.mul_assoc,
    Nat.cast_mul, Nat.cast_ofNat]; field_simp [hs.ne']; ring

/-- Global Lipschitzness of `∇ (gufmCentralRisk Ahat lamH 1)` for `d = 1`, `C = 2`, `n = 2`. -/
theorem lipschitzWith_grad_gufmCentralRisk (Ahat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (lamH : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (∇ (gufmCentralRisk (d := 1) Ahat lamH 1)) := by
  set Y := targetMatrix 2 2; set K0 : ℝ := ((1 / 4 : ℝ) * (9 / 16) * ‖Yᵀ * Y * Ahatᵀ‖ +
    (1 / 4 : ℝ) * (19 / 16) * ‖Yᵀ‖ ^ 2 * ‖Ahatᵀ‖) * ‖Ahat‖ + |lamH|
  refine ⟨Real.toNNReal K0, LipschitzWith.of_dist_le' fun H₁ H₂ ↦ ?_⟩
  simp only [dist_eq_norm, grad_gufmCentralRisk_d1_eq]
  set X₁ := H₁ * Ahat; set X₂ := H₂ * Ahat; set s₁ := ‖X₁‖ ^ 2 + 4; set s₂ := ‖X₂‖ ^ 2 + 4
  set p₁ := ‖X₁ * Yᵀ‖ ^ 2; set p₂ := ‖X₂ * Yᵀ‖ ^ 2
  set v₁ := s₁⁻¹ • X₁; set v₂ := s₂⁻¹ • X₂; set α₁ := p₁ / s₁; set α₂ := p₂ / s₂
  have ⟨hs₁, hs₂⟩ : 0 < s₁ ∧ 0 < s₂ := ⟨by positivity, by positivity⟩
  have hsq_diff {a b c d : ℝ} (h1 : |a - b| ≤ c) (h2 : 0 ≤ a + b) (h3 : a + b ≤ d) (hc : 0 ≤ c) :
      |a ^ 2 - b ^ 2| ≤ c * d := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg h2, mul_comm]; exact mul_le_mul h1 h3 h2 hc
  have hx_div (X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) : ‖X‖ / (‖X‖ ^ 2 + 4) ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (‖X‖ - 2)])
  have hs₁_inv : s₁⁻¹ ≤ 1 / 4 :=
    one_div (4 : ℝ) ▸ inv_anti₀ (by norm_num) (by dsimp [s₁]; linarith [sq_nonneg ‖X₁‖])
  have hv2_n : ‖v₂‖ = ‖X₂‖ / s₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₂), div_eq_inv_mul]
  have ⟨hα₁, hα₂⟩ : 0 ≤ α₁ ∧ 0 ≤ α₂ := ⟨by positivity, by positivity⟩
  have hα_le (X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) : ‖X * Yᵀ‖ ^ 2 / (‖X‖ ^ 2 + 4) ≤ ‖Yᵀ‖ ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr <| by
      nlinarith [sq_nonneg ‖Yᵀ‖, pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le X Yᵀ) 2]
  have hprod_bd : (‖X₁‖ + ‖X₂‖) * ‖X₂‖ / (s₁ * s₂) ≤ 5 / 16 := by
    rw [show (‖X₁‖ + ‖X₂‖) * ‖X₂‖ / (s₁ * s₂) = (‖X₁‖ / s₁) * (‖X₂‖ / s₂) + s₁⁻¹ * (‖X₂‖ ^ 2 / s₂)
      by field_simp [hs₁.ne', hs₂.ne']]
    have hx2 : ‖X₂‖ ^ 2 / s₂ ≤ 1 := (div_le_iff₀ hs₂).mpr (by dsimp [s₂]; linarith)
    linarith [mul_le_mul (hx_div X₁) (hx_div X₂) (by positivity) (by norm_num),
      mul_le_mul hs₁_inv hx2 (by positivity) (by norm_num)]
  have hdiv_prod {a c : ℝ} (hc : 0 ≤ c) (ha : a ≤ c * (‖X₁‖ + ‖X₂‖)) :
      a * ‖X₂‖ / (s₁ * s₂) ≤ (5 / 16 : ℝ) * c :=
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hprod_bd hc).trans_eq (by ring))
  have hs_x2_bd : |s₁ - s₂| * ‖X₂‖ / (s₁ * s₂) ≤ (5 / 16 : ℝ) * ‖X₁ - X₂‖ := hdiv_prod
    (norm_nonneg _) <| by
      simpa [s₁, s₂] using
        hsq_diff (abs_norm_sub_norm_le X₁ X₂) (by positivity) le_rfl (norm_nonneg _)
  have hv_diff : ‖v₁ - v₂‖ ≤ (9 / 16 : ℝ) * ‖X₁ - X₂‖ := by
    have hsplit : v₁ - v₂ = s₁⁻¹ • (X₁ - X₂) + ((s₂ - s₁) / (s₁ * s₂)) • X₂ := by
      ext i j; simp [v₁, v₂]; field_simp [hs₁.ne', hs₂.ne']; ring
    have htri : ‖v₁ - v₂‖ ≤ s₁⁻¹ * ‖X₁ - X₂‖ + |s₁ - s₂| * ‖X₂‖ / (s₁ * s₂) := by
      rw [hsplit]; refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₁), abs_div,
        abs_sub_comm s₂ s₁, abs_of_pos (mul_pos hs₁ hs₂), div_mul_eq_mul_div]
    linarith [show s₁⁻¹ * ‖X₁ - X₂‖ ≤ (1 / 4 : ℝ) * ‖X₁ - X₂‖ by gcongr]
  have hp_diff : |p₁ - p₂| ≤ ‖X₁ - X₂‖ * ‖Yᵀ‖ ^ 2 * (‖X₁‖ + ‖X₂‖) := by
    have h1 : |‖X₁ * Yᵀ‖ - ‖X₂ * Yᵀ‖| ≤ ‖X₁ - X₂‖ * ‖Yᵀ‖ :=
      (abs_norm_sub_norm_le (X₁ * Yᵀ) (X₂ * Yᵀ)).trans <| by
        rw [← Matrix.sub_mul]; exact frobenius_norm_mul_le _ _
    have h2 : ‖X₁ * Yᵀ‖ + ‖X₂ * Yᵀ‖ ≤ (‖X₁‖ + ‖X₂‖) * ‖Yᵀ‖ := by
      linarith [frobenius_norm_mul_le X₁ Yᵀ, frobenius_norm_mul_le X₂ Yᵀ]
    exact (hsq_diff h1 (by positivity) h2 (by positivity)).trans_eq (by ring)
  have hα_diff : |α₁ - α₂| * ‖v₂‖ ≤ (5 / 8 : ℝ) * ‖Yᵀ‖ ^ 2 * ‖X₁ - X₂‖ := by
    have hab : |α₁ - α₂| ≤ |p₁ - p₂| / s₁ + α₂ * |s₁ - s₂| / s₁ := by
      rw [show α₁ - α₂ = (p₁ - p₂) / s₁ + α₂ * (s₂ - s₁) / s₁ by
        dsimp [α₁, α₂]; field_simp [hs₁.ne', hs₂.ne']; ring]
      simpa [abs_div, abs_mul, abs_sub_comm s₂ s₁, abs_of_pos hs₁, abs_of_nonneg hα₂] using
        abs_add_le ((p₁ - p₂) / s₁) (α₂ * (s₂ - s₁) / s₁)
    have h1 := hdiv_prod (mul_nonneg (norm_nonneg _) (sq_nonneg ‖Yᵀ‖)) hp_diff
    have h2 : α₂ * (|s₁ - s₂| * ‖X₂‖ / (s₁ * s₂)) ≤ (5 / 16 : ℝ) * ‖Yᵀ‖ ^ 2 * ‖X₁ - X₂‖ :=
      (mul_le_mul (hα_le X₂) hs_x2_bd (by positivity) (sq_nonneg _)).trans_eq (by ring)
    have hmul : |α₁ - α₂| * ‖v₂‖ ≤ |p₁ - p₂| * ‖X₂‖ / (s₁ * s₂) +
        α₂ * (|s₁ - s₂| * ‖X₂‖ / (s₁ * s₂)) :=
      (mul_le_mul_of_nonneg_right hab (norm_nonneg v₂)).trans_eq
        (by rw [hv2_n]; field_simp [hs₁.ne', hs₂.ne'])
    linarith
  have hαv_diff : ‖α₁ • v₁ - α₂ • v₂‖ ≤ (19 / 16 : ℝ) * ‖Yᵀ‖ ^ 2 * ‖X₁ - X₂‖ := by
    have htri : ‖α₁ • v₁ - α₂ • v₂‖ ≤ α₁ * ‖v₁ - v₂‖ + |α₁ - α₂| * ‖v₂‖ := by
      rw [show α₁ • v₁ - α₂ • v₂ = α₁ • (v₁ - v₂) + (α₁ - α₂) • v₂ by
        simp only [smul_sub, sub_smul]; abel]
      exact (norm_add_le _ _).trans_eq (by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα₁])
    linarith [mul_le_mul (hα_le X₁) hv_diff (norm_nonneg _) (sq_nonneg _)]
  have hmain : (-(4 * s₁)⁻¹ • (X₁ * Yᵀ * Y * Ahatᵀ) + (p₁ / (4 * s₁ ^ 2)) • (X₁ * Ahatᵀ) +
        lamH • H₁) - (-(4 * s₂)⁻¹ • (X₂ * Yᵀ * Y * Ahatᵀ) + (p₂ / (4 * s₂ ^ 2)) • (X₂ * Ahatᵀ) +
        lamH • H₂) = (-(4 : ℝ)⁻¹ • ((v₁ - v₂) * (Yᵀ * Y * Ahatᵀ)) +
        (4 : ℝ)⁻¹ • ((α₁ • v₁ - α₂ • v₂) * Ahatᵀ)) + lamH • (H₁ - H₂) := by
    simp only [α₁, α₂, v₁, v₂, Matrix.sub_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    ext i j; simp; field_simp [hs₁.ne', hs₂.ne']; ring
  dsimp only [X₁, X₂, s₁, s₂, p₁, p₂, Y] at hmain; rw [hmain]
  have hx_le : ‖X₁ - X₂‖ ≤ ‖H₁ - H₂‖ * ‖Ahat‖ := by
    simpa [X₁, X₂, Matrix.sub_mul] using frobenius_norm_mul_le (H₁ - H₂) Ahat
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, show |(4 : ℝ)⁻¹| = 1 / 4 by norm_num]
  have h1 := (frobenius_norm_mul_le (v₁ - v₂) (Yᵀ * Y * Ahatᵀ)).trans (mul_le_mul_of_nonneg_right
    (hv_diff.trans (mul_le_mul_of_nonneg_left hx_le (by norm_num))) (norm_nonneg _))
  have h2 := (frobenius_norm_mul_le (α₁ • v₁ - α₂ • v₂) Ahatᵀ).trans (mul_le_mul_of_nonneg_right
    (hαv_diff.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))) (norm_nonneg _))
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))) le_rfl).trans_eq (by dsimp [K0]; ring)

/-! ### 4. Standard-Lean-Axioms Disproofs of `thm:grad_flow` -/

private lemma exists_pos_Ioo_pos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hf0 : f 0 = 0) (hpos : 0 < f') : ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, 0 < f t := by
  have hlim : Filter.Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 f') := by
    simpa [smul_eq_mul, mul_comm, div_eq_mul_inv, zero_add] using hf.tendsto_slope_zero_right
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hlim.eventually (Ioi_mem_nhds hpos)).and self_mem_nhdsWithin)) with ⟨T, hT, hp⟩
  refine ⟨T, hT, fun t ⟨ht0, htT⟩ ↦ ?_⟩
  have hdt := (hp (by simpa [Real.dist_eq, abs_of_pos ht0] using htT) ht0).1
  rw [hf0, sub_zero] at hdt; simpa [div_mul_cancel₀ (f t) ht0.ne'] using mul_pos hdt ht0

private lemma exists_pos_Ioo_lt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hneg : f' < 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, f t < f 0 :=
  let ⟨T, hT, h⟩ := exists_pos_Ioo_pos (hf.fun_neg.sub_const (-f 0)) (sub_self _)
    (neg_pos.mpr hneg); ⟨T, hT, fun t ht ↦ by linarith [h t ht]⟩

private lemma hasDerivAt_negGradFlow_zero_matrix {m k : Type*} [Fintype m] [Fintype k]
    (f : Matrix m k ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K (∇ f)) (H₀ : Matrix m k ℝ) :
    HasDerivAt (fun t ↦ TauCeti.negativeGradientFlow f hf t H₀) (-∇ f H₀) 0 := by
  refine hasDerivAt_pi.mpr fun r ↦ hasDerivAt_pi.mpr fun v ↦
    hasDerivAt_iff_tendsto.mpr (squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_)
      ((@hasDerivAt_iff_tendsto ℝ _ _ Matrix.frobeniusNormedAddCommGroup
        Matrix.frobeniusInnerProductSpace.toNormedSpace _ _ _).mp
        (TauCeti.hasDerivAt_negativeGradientFlow_zero f hf H₀)))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [frobenius_smul_eq (t - 0) (-∇ f H₀)]
  simpa only [Matrix.sub_apply, Matrix.smul_apply] using Matrix.norm_apply_le_frobenius_norm
    (TauCeti.negativeGradientFlow f hf t H₀ - TauCeti.negativeGradientFlow f hf 0 H₀ -
      @HSMul.hSMul _ _ _ (@instHSMul _ _ Matrix.smul) (t - 0) (-∇ f H₀)) r v

private lemma negGradFlow_witness (Ahat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (lamH : ℝ) (H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ)
    (P : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ → Prop)
    (h : ∀ {K : ℝ≥0} (hf : LipschitzWith K (∇ (gufmCentralRisk (d := 1) Ahat lamH 1))),
      let f := gufmCentralRisk (d := 1) Ahat lamH 1; let γ := TauCeti.negativeGradientFlow f hf
      HasDerivAt (fun t ↦ γ t H₀) (-∇ f H₀) 0 → ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, P (γ t H₀)) :
    ∃ T > 0, (∃ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        γ.IsNegativeGradient (gufmCentralRisk Ahat lamH 1)) ∧
      ∀ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        γ.IsNegativeGradient (gufmCentralRisk Ahat lamH 1) → ∀ t ∈ Set.Ioo 0 T, P (γ t H₀) := by
  obtain ⟨_, hf⟩ := lipschitzWith_grad_gufmCentralRisk Ahat lamH
  set f := gufmCentralRisk (d := 1) Ahat lamH 1; set γ := TauCeti.negativeGradientFlow f hf
  obtain ⟨T, hT, hPT⟩ := h hf (hasDerivAt_negGradFlow_zero_matrix f hf H₀)
  refine ⟨T, hT, ⟨γ, TauCeti.isNegativeGradient_negativeGradientFlow f hf⟩, fun γ' hγ' t ht ↦ ?_⟩
  have heq : γ' t H₀ = γ t H₀ := by
    simpa [Flow.map_zero_apply] using
      TauCeti.eq_negativeGradientFlow f hf (hγ'.isIntegralCurve H₀) t
  exact heq ▸ hPT t ht

private lemma sigmaW_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaW H).trace =
      (8 : ℝ)⁻¹ * ((H 0 (0, 0) - H 0 (0, 1)) ^ 2 + (H 0 (1, 0) - H 0 (1, 1)) ^ 2) := by
  rw [sigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.sub_apply,
    hCol_apply, classMean_apply, smul_eq_mul]; norm_num; ring

private lemma sigmaB_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaB H).trace =
      (16 : ℝ)⁻¹ * ((H 0 (0, 0) + H 0 (0, 1)) - (H 0 (1, 0) + H 0 (1, 1))) ^ 2 := by
  rw [sigmaB_finTwo_eq_vecMulVec]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, classMean_apply, Fin.sum_univ_two,
    smul_eq_mul]; norm_num; ring

private lemma hasDerivAt_sigmaW_trace_d1 {H : ℝ → Matrix (Fin 1) (Fin 2 × Fin 2) ℝ}
    {V : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ} {t : ℝ} (hH : HasDerivAt H V t) :
    HasDerivAt (fun s ↦ (sigmaW (H s)).trace)
      ((4 : ℝ)⁻¹ * ((H t 0 (0, 0) - H t 0 (0, 1)) * (V 0 (0, 0) - V 0 (0, 1)) +
        (H t 0 (1, 0) - H t 0 (1, 1)) * (V 0 (1, 0) - V 0 (1, 1)))) t := by
  have he (c i : Fin 2) : HasDerivAt (fun s ↦ H s 0 (c, i)) (V 0 (c, i)) t :=
    (entryCLM 0 (c, i)).hasFDerivAt.comp_hasDerivAt t hH
  simp_rw [sigmaW_trace_d1_eq]; exact (((hasDerivAt_sq ((he 0 0).fun_sub (he 0 1))).fun_add
    (hasDerivAt_sq ((he 1 0).fun_sub (he 1 1)))).const_mul (8 : ℝ)⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_sigmaB_trace_d1 {H : ℝ → Matrix (Fin 1) (Fin 2 × Fin 2) ℝ}
    {V : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ} {t : ℝ} (hH : HasDerivAt H V t) :
    HasDerivAt (fun s ↦ (sigmaB (H s)).trace)
      ((8 : ℝ)⁻¹ * ((H t 0 (0, 0) + H t 0 (0, 1)) - (H t 0 (1, 0) + H t 0 (1, 1))) *
        ((V 0 (0, 0) + V 0 (0, 1)) - (V 0 (1, 0) + V 0 (1, 1)))) t := by
  have he (c i : Fin 2) : HasDerivAt (fun s ↦ H s 0 (c, i)) (V 0 (c, i)) t :=
    (entryCLM 0 (c, i)).hasFDerivAt.comp_hasDerivAt t hH
  simp_rw [sigmaB_trace_d1_eq]; exact ((hasDerivAt_sq (((he 0 0).fun_add (he 0 1)).fun_sub
    ((he 1 0).fun_add (he 1 1)))).const_mul (16 : ℝ)⁻¹).congr_deriv (by ring)

private lemma smul_pertE1_bounds {ε E_bound : ℝ} (hε : 0 < ε) (hbd : 3 * ε ≤ E_bound) :
    let E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := ε • pertE1
    Eᵀ = E ∧ E ≠ 0 ∧ (0 < ‖E‖ ∧ ‖E‖ < E_bound) ∧
      (0 < ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ∧
        ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ < E_bound) := by
  dsimp only; set E := ε • pertE1
  have hfn : ‖E‖ = ε * ‖pertE1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  obtain ⟨hf1, hf2⟩ := frobenius_norm_pertE1_bounds
  obtain ⟨ho1, ho2⟩ := l2Op_norm_smul_pertE1_bounds hε; rw [Matrix.l2_opNorm_def] at ho1 ho2
  exact ⟨by rw [Matrix.transpose_smul, pertE1_transpose], norm_pos_iff.mp (hfn ▸ mul_pos hε hf1),
    ⟨hfn ▸ mul_pos hε hf1, hfn ▸ by nlinarith⟩, ho1, by linarith⟩

private lemma row4_mul_pertAhat (M : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (ε : ℝ) :
    let Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
    let m0 := (99 / 200 : ℝ) * (M 0 (0, 0) + M 0 (0, 1)) +
      (1 / 200 : ℝ) * (M 0 (1, 0) + M 0 (1, 1))
    let m1 := (1 / 200 : ℝ) * (M 0 (0, 0) + M 0 (0, 1)) +
      (99 / 200 : ℝ) * (M 0 (1, 0) + M 0 (1, 1))
    (M * Ahat) 0 (0, 0) = m0 + ε * (M 0 (0, 0) - M 0 (1, 0)) ∧
      (M * Ahat) 0 (0, 1) = m0 - ε * (M 0 (0, 1) - M 0 (1, 1)) ∧
      (M * Ahat) 0 (1, 0) = m1 - ε * (M 0 (0, 0) - M 0 (1, 0)) ∧
      (M * Ahat) 0 (1, 1) = m1 + ε * (M 0 (0, 1) - M 0 (1, 1)) := by
  dsimp only; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, expSSBMNormAdj_apply, pertE1_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp; norm_num; ring)

private lemma frob_norm_sq_1x4 (M : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 (0, 0) ^ 2 + M 0 (0, 1) ^ 2 + M 0 (1, 0) ^ 2 + M 0 (1, 1) ^ 2 := by
  rw [← frobeniusSq_eq_norm_sq, frobeniusSq_def, Fin.sum_univ_one, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]; ring

private lemma mul_targetMatrix22_transpose (X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (X * (targetMatrix 2 2)ᵀ) 0 0 = X 0 (0, 0) + X 0 (0, 1) ∧
      (X * (targetMatrix 2 2)ᵀ) 0 1 = X 0 (1, 0) + X 0 (1, 1) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma mul_targetMatrix22_YtY (X : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) (c i : Fin 2) :
    (X * (targetMatrix 2 2)ᵀ * targetMatrix 2 2) 0 (c, i) = (X * (targetMatrix 2 2)ᵀ) 0 c := by
  fin_cases c <;> simp [Matrix.mul_apply]

private lemma neg_grad_pert_mkRow4_V_eq (a b c d lamH ε : ℝ) :
    let Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1; let H₀ := mkRow4 a b c d
    let X := H₀ * Ahat; let s := ‖X‖ ^ 2 + 4; let p := ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2
    (-∇ (gufmCentralRisk Ahat lamH 1) H₀) = (4 * s)⁻¹ •
      (X * (targetMatrix 2 2)ᵀ * targetMatrix 2 2 * Ahat) - (p / (4 * s ^ 2)) • (X * Ahat) -
      lamH • H₀ := by
  dsimp only; rw [grad_gufmCentralRisk_d1_eq]; ext i j
  simp [expSSBMNormAdj_transpose, pertE1_transpose]; ring

private lemma neg_grad_pert_mkRow4_diff (a b c d lamH ε : ℝ) :
    let Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1; let H₀ := mkRow4 a b c d
    let V := -∇ (gufmCentralRisk Ahat lamH 1) H₀; let X := H₀ * Ahat; let s := ‖X‖ ^ 2 + 4
    let p := ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2
    let r₀ := X 0 (0, 0) + X 0 (0, 1); let r₁ := X 0 (1, 0) + X 0 (1, 1)
    V 0 (0, 0) - V 0 (0, 1) = ε * (r₀ - r₁) * (2 * s - p) / (4 * s ^ 2) - lamH * (a - b) ∧
      V 0 (1, 0) - V 0 (1, 1) = -ε * (r₀ - r₁) * (2 * s - p) / (4 * s ^ 2) - lamH * (c - d) ∧
      2 * s - p = (X 0 (0, 0) - X 0 (0, 1)) ^ 2 + (X 0 (1, 0) - X 0 (1, 1)) ^ 2 + 8 ∧ 4 ≤ s ∧
      r₀ - r₁ = (49 / 50) * ((a + b) - (c + d)) + 2 * ε * ((a - b) - (c - d)) ∧
      X 0 (0, 0) - X 0 (0, 1) = ε * ((a + b) - (c + d)) ∧
      X 0 (1, 0) - X 0 (1, 1) = -ε * ((a + b) - (c + d)) := by
  dsimp only; set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
  set H₀ := mkRow4 a b c d; set X := H₀ * Ahat; set s := ‖X‖ ^ 2 + 4
  set p := ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2; set r₀ := X 0 (0, 0) + X 0 (0, 1)
  set r₁ := X 0 (1, 0) + X 0 (1, 1); have hs_ne : s ≠ 0 := by positivity
  obtain ⟨hx00, hx01, hx10, hx11⟩ := row4_mul_pertAhat H₀ ε
  simp only [H₀, mkRow4_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hx00 hx01 hx10 hx11
  obtain ⟨hy0, hy1⟩ := mul_targetMatrix22_transpose X; obtain ⟨hxy00, hxy01, hxy10, hxy11⟩ :=
    row4_mul_pertAhat (X * (targetMatrix 2 2)ᵀ * targetMatrix 2 2) ε
  simp only [mul_targetMatrix22_YtY, hy0, hy1] at hxy00 hxy01 hxy10 hxy11
  obtain ⟨hxa00, hxa01, hxa10, hxa11⟩ := row4_mul_pertAhat X ε
  have h2sp : 2 * s - p =
      (X 0 (0, 0) - X 0 (0, 1)) ^ 2 + (X 0 (1, 0) - X 0 (1, 1)) ^ 2 + 8 := by
    rw [show p = r₀ ^ 2 + r₁ ^ 2 by dsimp [p, r₀, r₁]; rw [← frobeniusSq_eq_norm_sq,
      frobeniusSq_def, Fin.sum_univ_one, Fin.sum_univ_two, hy0, hy1]]
    dsimp [s]; rw [frob_norm_sq_1x4]; dsimp [r₀, r₁]; ring
  refine ⟨?_, ?_, h2sp, by dsimp [s]; linarith [sq_nonneg ‖X‖],
    by dsimp only [r₀, r₁, X, Ahat, H₀]; rw [hx00, hx01, hx10, hx11]; ring,
    by dsimp only [X, Ahat, H₀]; rw [hx00, hx01]; ring,
    by dsimp only [X, Ahat, H₀]; rw [hx10, hx11]; ring⟩ <;>
  · dsimp only [Ahat, H₀, X, s, p, r₀, r₁]; rw [neg_grad_pert_mkRow4_V_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mkRow4_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    first | rw [hxy00, hxy01, hxa00, hxa01] | rw [hxy10, hxy11, hxa10, hxa11]
    field_simp [hs_ne]; ring

private lemma neg_grad_pert_mkRow4_collapsed_sumDiff (R lamH ε : ℝ) :
    let Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
    let H₀ := mkRow4 R R (-R) (-R); let V := -∇ (gufmCentralRisk Ahat lamH 1) H₀
    let s := ‖H₀ * Ahat‖ ^ 2 + 4
    (V 0 (0, 0) + V 0 (0, 1)) - (V 0 (1, 0) + V 0 (1, 1)) =
      8 * (49 / 50) ^ 2 * R / s ^ 2 - 4 * lamH * R ∧
      s = 4 * (49 / 50) ^ 2 * R ^ 2 + 16 * ε ^ 2 * R ^ 2 + 4 ∧
      4 ≤ s ∧ 4 * (49 / 50) ^ 2 * R ^ 2 ≤ s := by
  dsimp only; set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
  set H₀ := mkRow4 R R (-R) (-R); set X := H₀ * Ahat; set s := ‖X‖ ^ 2 + 4
  set p := ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2; have hs_ne : s ≠ 0 := by positivity
  obtain ⟨hx00, hx01, hx10, hx11⟩ := row4_mul_pertAhat H₀ ε
  simp only [H₀, mkRow4_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hx00 hx01 hx10 hx11
  have hs_eq : s = 4 * (49 / 50) ^ 2 * R ^ 2 + 16 * ε ^ 2 * R ^ 2 + 4 := by
    dsimp only [s, X, Ahat, H₀]; rw [frob_norm_sq_1x4, hx00, hx01, hx10, hx11]; ring
  obtain ⟨hy0, hy1⟩ := mul_targetMatrix22_transpose X
  have hy0' : (X * (targetMatrix 2 2)ᵀ) 0 0 = (49 / 25 : ℝ) * R := by
    dsimp only [X, Ahat, H₀] at hy0 ⊢; rw [hy0, hx00, hx01]; ring
  have hy1' : (X * (targetMatrix 2 2)ᵀ) 0 1 = -(49 / 25 : ℝ) * R := by
    dsimp only [X, Ahat, H₀] at hy1 ⊢; rw [hy1, hx10, hx11]; ring
  have hp_eq : p = 8 * (49 / 50) ^ 2 * R ^ 2 := by
    dsimp [p]; rw [← frobeniusSq_eq_norm_sq, frobeniusSq_def, Fin.sum_univ_one, Fin.sum_univ_two,
      hy0', hy1']; ring
  obtain ⟨hxy00, hxy01, hxy10, hxy11⟩ :=
    row4_mul_pertAhat (X * (targetMatrix 2 2)ᵀ * targetMatrix 2 2) ε
  simp only [mul_targetMatrix22_YtY, hy0', hy1'] at hxy00 hxy01 hxy10 hxy11
  obtain ⟨hxa00, hxa01, hxa10, hxa11⟩ := row4_mul_pertAhat X ε
  rw [show X 0 (0, 0) = _ from hx00, show X 0 (0, 1) = _ from hx01,
    show X 0 (1, 0) = _ from hx10, show X 0 (1, 1) = _ from hx11] at hxa00 hxa01 hxa10 hxa11
  refine ⟨?_, hs_eq, by rw [hs_eq]; nlinarith [sq_nonneg (49 / 50 * R), sq_nonneg (ε * R)],
    by rw [hs_eq]; nlinarith [sq_nonneg (ε * R)]⟩
  rw [neg_grad_pert_mkRow4_V_eq R R (-R) (-R) lamH ε]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mkRow4_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero]; rw [show H₀ * Ahat = X from rfl, show ‖X‖ ^ 2 + 4 = s from rfl,
    show ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2 = p from rfl, hxy00, hxy01, hxy10, hxy11, hxa00, hxa01,
    hxa10, hxa11, hp_eq, hs_eq]; field_simp [hs_ne]; ring

private lemma mkRow4_collapsed_props {R : ℝ} (hR : 0 < R) :
    let H₀ := mkRow4 R R (-R) (-R)
    IsCollapsed H₀ ∧ (sigmaW H₀).trace = 0 ∧ sigmaW H₀ = 0 ∧
      (sigmaB H₀).trace = R ^ 2 ∧ sigmaB H₀ ≠ 0 := by
  dsimp only; set H₀ := mkRow4 R R (-R) (-R)
  have hcol : IsCollapsed H₀ := by
    rw [isCollapsed_def]; intro c i j; ext r; fin_cases r
    fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [H₀]
  have htrW : (sigmaW H₀).trace = 0 := by rw [sigmaW_trace_d1_eq]; simp [H₀]
  have htrB : (sigmaB H₀).trace = R ^ 2 := by rw [sigmaB_trace_d1_eq]; simp [H₀]; ring
  exact ⟨hcol, htrW, (sigmaW_posSemidef H₀).trace_eq_zero_iff.mp htrW, htrB,
    fun h ↦ by rw [h, Matrix.trace_zero] at htrB; nlinarith⟩

private lemma collapsed_row4_pert_increase {R lamH ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    let Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
    let H₀ := mkRow4 R R (-R) (-R); let f := gufmCentralRisk (d := 1) Ahat lamH 1
    ∀ {K : ℝ≥0} (hf : LipschitzWith K (∇ f)), let γ := TauCeti.negativeGradientFlow f hf
      HasDerivAt (fun t ↦ γ t H₀) (-∇ f H₀) 0 →
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, (sigmaW H₀).trace < (sigmaW (γ t H₀)).trace ∧
        nc1Tilde H₀ < nc1Tilde (γ t H₀) ∧ 0 < (sigmaB (γ t H₀)).trace := by
  dsimp only; intro K hf hd0; set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + ε • pertE1
  set H₀ := mkRow4 R R (-R) (-R); set f := gufmCentralRisk (d := 1) Ahat lamH 1
  set γ := TauCeti.negativeGradientFlow f hf; set V := -∇ f H₀
  obtain ⟨_, htrW0, _, htrB0, _⟩ := mkRow4_collapsed_props hR
  have he (c i : Fin 2) : HasDerivAt (fun t ↦ γ t H₀ 0 (c, i)) (V 0 (c, i)) 0 :=
    (entryCLM 0 (c, i)).hasFDerivAt.comp_hasDerivAt 0 hd0
  obtain ⟨hv0, _, h2sp, _, hr_eq, _, _⟩ := neg_grad_pert_mkRow4_diff R R (-R) (-R) lamH ε
  have hV_pos : 0 < V 0 (0, 0) - V 0 (0, 1) := by
    dsimp only [V, f, H₀, Ahat] at hv0 ⊢; rw [hv0, hr_eq, h2sp]
    simp only [sub_self, mul_zero, sub_zero]
    exact div_pos (mul_pos (mul_pos hε (by linarith)) (by positivity)) (by positivity)
  obtain ⟨T₁, hT₁, hpos₁⟩ := exists_pos_Ioo_pos ((he 0 0).fun_sub (he 0 1))
    (by simp [γ, Flow.map_zero_apply, H₀]) hV_pos
  have hB0_pos : 0 < (sigmaB (γ 0 H₀)).trace := by rw [Flow.map_zero_apply, htrB0]; positivity
  obtain ⟨T₂, hT₂, hpos₂⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_sigmaB_trace_d1 hd0).continuousAt.eventually (Ioi_mem_nhds hB0_pos))
  refine ⟨min T₁ T₂, lt_min hT₁ hT₂, fun t ⟨ht0, htT⟩ ↦ ?_⟩
  have hW_pos : 0 < (sigmaW (γ t H₀)).trace := by
    rw [sigmaW_trace_d1_eq]
    nlinarith [sq_pos_of_pos (hpos₁ t ⟨ht0, htT.trans_le (min_le_left _ _)⟩),
      sq_nonneg (γ t H₀ 0 (1, 0) - γ t H₀ 0 (1, 1))]
  have hB_pos : 0 < (sigmaB (γ t H₀)).trace := hpos₂ (by
    simpa [Real.dist_eq, abs_of_pos ht0] using htT.trans_le (min_le_right _ _))
  exact ⟨htrW0 ▸ hW_pos,
    by rw [nc1Tilde_def, nc1Tilde_def, htrW0, zero_div]; exact div_pos hW_pos hB_pos, hB_pos⟩

private lemma covMtilde_mkRow4_sym (a b : ℝ) :
    let H₀ := mkRow4 a b (-b) (-a); let s : ℝ := (49 / 50 : ℝ) ^ 2 * (a + b) ^ 2 + 4
    covJ 2 (99 / 100) (1 / 100) H₀ = ((49 / 50 : ℝ) ^ 2 * (a + b) ^ 2) • 1 ∧
      covM 2 (99 / 100) (1 / 100) 1 H₀ = s⁻¹ • 1 ∧
      covMtilde 2 (99 / 100) (1 / 100) 1 H₀ = (4 / s ^ 2) • 1 ∧
      sigmaB H₀ = ((a + b) / 2) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  dsimp only; set H₀ := mkRow4 a b (-b) (-a); set s : ℝ := (49 / 50 : ℝ) ^ 2 * (a + b) ^ 2 + 4
  have hcm0 : classMean H₀ 0 0 = (a + b) / 2 := by
    simp [classMean_apply, Fin.sum_univ_two, H₀]; ring
  have hcm1 : classMean H₀ 1 0 = -((a + b) / 2) := by
    simp [classMean_apply, Fin.sum_univ_two, H₀]; ring
  have hgm : globalMean H₀ 0 = 0 := by simp [globalMean_apply, Fin.sum_univ_two, H₀]
  have hSB : sigmaB H₀ = ((a + b) / 2) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [sigmaB_def]; ext i j; fin_cases i; fin_cases j
    simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, hcm0, hcm1, hgm]; ring
  have hJ : covJ 2 (99 / 100) (1 / 100) H₀ = ((49 / 50 : ℝ) ^ 2 * (a + b) ^ 2) • 1 := by
    rw [covJ_def, tildeSigmaB_def, hSB]; ext i j; fin_cases i; fin_cases j
    simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, hcm0, hcm1]; ring
  have hM : covM 2 (99 / 100) (1 / 100) 1 H₀ = s⁻¹ • 1 := by
    rw [covM_def, hJ]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [s]; field_simp [(by positivity : s ≠ 0)]
  refine ⟨hJ, hM, ?_, hSB⟩; rw [covMtilde_eq_smul_sq Nat.two_pos zero_lt_one (by norm_num), hM]
  ext i j; fin_cases i; fin_cases j; simp; field_simp [(by positivity : s ≠ 0)]

/-- Even at `E = 0`, `thm:grad_flow` fails when `α` is quantified before `H₀`: for any `α > 0`
and any `lamH ∈ (0, α)`, large `‖H₀‖` shrinks `covMtilde` so `Tr(Σ_B)` strictly decreases. -/
theorem thm_grad_flow_E_zero_large_R_disproof :
    ∀ α > 0, ∀ lamH ∈ Set.Ioo 0 α,
      ∃ H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ, IsCollapsed H₀ ∧ sigmaB H₀ ≠ 0 ∧
        ∃ T > 0, (∃ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
            (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100)) lamH 1)) ∧
          ∀ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
              (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100)) lamH 1) →
            ∀ t ∈ Set.Ioo 0 T, (sigmaB (γ t H₀)).trace < (sigmaB H₀).trace := by
  intro α hα lamH ⟨hlam_pos, _⟩; set R : ℝ := 1 + 2 / lamH; set H₀ := mkRow4 R R (-R) (-R)
  have hR_pos : 0 < R := by linarith [div_pos two_pos hlam_pos]
  obtain ⟨hcol, _, _, _, hB0⟩ := mkRow4_collapsed_props hR_pos
  refine ⟨H₀, hcol, hB0, negGradFlow_witness (expSSBMNormAdj 2 (99 / 100) (1 / 100)) lamH H₀
    (fun M ↦ (sigmaB M).trace < (sigmaB H₀).trace) fun hf hd0 ↦ ?_⟩
  set γ := TauCeti.negativeGradientFlow
    (gufmCentralRisk (d := 1) (expSSBMNormAdj 2 (99 / 100) (1 / 100)) lamH 1) hf
  obtain ⟨_, _, hMt, hSB⟩ := covMtilde_mkRow4_sym R R
  set s : ℝ := (49 / 50 : ℝ) ^ 2 * (R + R) ^ 2 + 4; have hs_pos : 0 < s := by positivity
  have hdB : HasDerivAt (fun s' ↦ (sigmaB (γ s' H₀)).trace)
      (((49 / 50 : ℝ) ^ 2 * (4 / s ^ 2) - 2 * lamH) * R ^ 2) 0 := by
    refine (hasDerivAt_trace_sigmaB_E_zero (d := 1) (n := 2) (p := 99 / 100) (q := 1 / 100)
      Nat.two_pos (by norm_num) zero_lt_one lamH 0 (by rwa [Flow.map_zero_apply])).congr_deriv ?_
    rw [Flow.map_zero_apply, hMt, hSB]; simp [Matrix.trace]; norm_num; ring
  have hneg : ((49 / 50 : ℝ) ^ 2 * (4 / s ^ 2) - 2 * lamH) * R ^ 2 < 0 := by
    have hs_sq : 64 * (49 / 50 : ℝ) ^ 2 * R ^ 2 ≤ s ^ 2 := by
      dsimp [s]; nlinarith [sq_nonneg (4 * (49 / 50 : ℝ) ^ 2 * R ^ 2 - 4)]
    have hlamR : 2 < lamH * R ^ 2 := by
      have h1 : lamH * R = lamH + 2 := by dsimp [R]; field_simp [hlam_pos.ne']
      nlinarith [show 1 < R by dsimp [R]; linarith [div_pos two_pos hlam_pos]]
    have hdiv : (49 / 50 : ℝ) ^ 2 * (4 / s ^ 2) < 2 * lamH := by
      rw [show (49 / 50 : ℝ) ^ 2 * (4 / s ^ 2) = 4 * (49 / 50 : ℝ) ^ 2 / s ^ 2 by ring,
        div_lt_iff₀ (sq_pos_of_pos hs_pos)]
      nlinarith [hs_sq, show (0 : ℝ) < (49 / 50 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_pos_of_pos hR_pos]
  obtain ⟨T, hT, hlt⟩ := exists_pos_Ioo_lt hdB hneg
  exact ⟨T, hT, fun t ht ↦ by simpa [Flow.map_zero_apply] using hlt t ht⟩

/-- Simultaneous failure of all three monotonicity claims of `thm:grad_flow` (`Tr(Σ_W)`,
`Tr(Σ_B)`, and `NC̃_1`). -/
theorem thm_grad_flow_disproof_all_three :
    ∀ α > 0, ∀ E_bound > 0, ∃ lamH ∈ Set.Ioo 0 α, ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        Eᵀ = E ∧ E ≠ 0 ∧ (0 < ‖E‖ ∧ ‖E‖ < E_bound) ∧
          (0 < ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ∧
            ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ < E_bound) ∧
          ∃ H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ, IsCollapsed H₀ ∧ sigmaB H₀ ≠ 0 ∧
            ∃ T > 0, (∃ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
                (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1)) ∧
              ∀ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
                  (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1) →
                ∀ t ∈ Set.Ioo 0 T, (sigmaW H₀).trace < (sigmaW (γ t H₀)).trace ∧
                    (sigmaB (γ t H₀)).trace < (sigmaB H₀).trace ∧
                    nc1Tilde H₀ < nc1Tilde (γ t H₀) := by
  intro α hα E_bound _
  set lamH : ℝ := min (α / 2) 1; set ε : ℝ := min (E_bound / 4) (1 / 1000)
  set R : ℝ := 1 + 1 / lamH; set E := ε • pertE1
  set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + E; set H₀ := mkRow4 R R (-R) (-R)
  have hlam_pos : 0 < lamH := lt_min (half_pos hα) zero_lt_one
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hR_pos : 0 < R := by linarith [one_div_pos.mpr hlam_pos]
  rcases smul_pertE1_bounds (E_bound := E_bound) hε_pos
    (by linarith [min_le_left (E_bound / 4) (1 / 1000)]) with ⟨hEt, hE_ne, hEf, hEo⟩
  obtain ⟨hcol, _, _, _, hB0⟩ := mkRow4_collapsed_props hR_pos
  refine ⟨lamH, ⟨hlam_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, E, hEt, hE_ne, hEf,
    hEo, H₀, hcol, hB0, negGradFlow_witness Ahat lamH H₀ (fun M ↦
      (sigmaW H₀).trace < (sigmaW M).trace ∧ (sigmaB M).trace < (sigmaB H₀).trace ∧
      nc1Tilde H₀ < nc1Tilde M) fun hf hd0 ↦ ?_⟩
  set f := gufmCentralRisk (d := 1) Ahat lamH 1; set γ := TauCeti.negativeGradientFlow f hf
  obtain ⟨T₁, hT₁, hWnc⟩ := collapsed_row4_pert_increase hR_pos hε_pos hf hd0
  obtain ⟨hsum, _, hs4, hsr⟩ := neg_grad_pert_mkRow4_collapsed_sumDiff R lamH ε
  set s := ‖H₀ * Ahat‖ ^ 2 + 4; have hdB : HasDerivAt (fun s' ↦ (sigmaB (γ s' H₀)).trace)
      ((R / 2) * (8 * (49 / 50 : ℝ) ^ 2 * R / s ^ 2 - 4 * lamH * R)) 0 := by
    refine (hasDerivAt_sigmaB_trace_d1 hd0).congr_deriv ?_
    rw [Flow.map_zero_apply]; dsimp only [f, Ahat, H₀]; rw [hsum]
    simp only [mkRow4_apply, Fin.isValue, ↓reduceIte, one_ne_zero, s, Ahat, H₀]; ring
  have hB_neg : (R / 2) * (8 * (49 / 50 : ℝ) ^ 2 * R / s ^ 2 - 4 * lamH * R) < 0 := by
    have hlamR : 1 < lamH * R := by
      rw [show lamH * R = lamH + 1 by dsimp [R]; field_simp [hlam_pos.ne']]; linarith
    have hR_gt : 1 < R := by dsimp [R]; linarith [one_div_pos.mpr hlam_pos]
    have h1 : 8 * (49 / 50 : ℝ) ^ 2 * R < 2 * s := by
      nlinarith [hsr, show R < R ^ 2 by nlinarith, show (0 : ℝ) < (49 / 50 : ℝ) ^ 2 by norm_num]
    exact mul_neg_of_pos_of_neg (half_pos hR_pos)
      (sub_neg.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [hs4, hlamR, h1])))
  obtain ⟨T₂, hT₂, hlt₂⟩ := exists_pos_Ioo_lt hdB hB_neg
  refine ⟨min T₁ T₂, lt_min hT₁ hT₂, fun t ⟨ht0, htT⟩ ↦ ?_⟩
  obtain ⟨hW, hnc, _⟩ := hWnc t ⟨ht0, htT.trans_le (min_le_left _ _)⟩
  exact ⟨hW, by simpa [Flow.map_zero_apply] using hlt₂ t ⟨ht0, htT.trans_le (min_le_right _ _)⟩,
    hnc⟩

/-- Disproof with a fixed generic non-collapsed initial matrix `H₀ = !![3, 1, -1, -2]` outside
`∀ α E_bound`: choosing `lamH ≪ ε` causes `Tr(Σ_W)` to strictly increase. -/
theorem thm_grad_flow_disproof_fixed_generic_H0 :
    let H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := mkRow4 3 1 (-1) (-2)
    sigmaW H₀ ≠ 0 ∧ sigmaB H₀ ≠ 0 ∧ ∀ α > 0, ∀ E_bound > 0,
        ∃ lamH ∈ Set.Ioo 0 α, ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
          Eᵀ = E ∧ E ≠ 0 ∧ (0 < ‖E‖ ∧ ‖E‖ < E_bound) ∧
            (0 < ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ∧
              ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ < E_bound) ∧
            ∃ T > 0, (∃ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
                (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1)) ∧
              ∀ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
                  (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1) →
                ∀ t ∈ Set.Ioo 0 T, (sigmaW H₀).trace < (sigmaW (γ t H₀)).trace := by
  dsimp only; set H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := mkRow4 3 1 (-1) (-2)
  have htrW0 : (sigmaW H₀).trace = 5 / 8 := by rw [sigmaW_trace_d1_eq]; simp [H₀]; norm_num
  have htrB0 : (sigmaB H₀).trace = 49 / 16 := by rw [sigmaB_trace_d1_eq]; simp [H₀]; norm_num
  refine ⟨fun h ↦ by rw [h, Matrix.trace_zero] at htrW0; norm_num at htrW0,
    fun h ↦ by rw [h, Matrix.trace_zero] at htrB0; norm_num at htrB0, fun α hα E_bound _ ↦ ?_⟩
  set ε : ℝ := min (E_bound / 4) (1 / 1000); set lamH : ℝ := min (α / 2) (10 ^ (-5 : ℤ) * ε)
  set E := ε • pertE1; set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + E
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 1000 := min_le_right _ _
  have hlam_pos : 0 < lamH := lt_min (half_pos hα) (by positivity)
  have hlam_le : lamH ≤ ε / 100000 := (min_le_right _ _).trans_eq (by norm_num; ring)
  rcases smul_pertE1_bounds (E_bound := E_bound) hε_pos
    (by linarith [min_le_left (E_bound / 4) (1 / 1000)]) with ⟨hEt, hE_ne, hEf, hEo⟩
  refine ⟨lamH, ⟨hlam_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, E, hEt, hE_ne, hEf,
    hEo, negGradFlow_witness Ahat lamH H₀ (fun M ↦ (sigmaW H₀).trace < (sigmaW M).trace)
      fun hf hd0 ↦ ?_⟩
  set f := gufmCentralRisk (d := 1) Ahat lamH 1; set γ := TauCeti.negativeGradientFlow f hf
  rcases neg_grad_pert_mkRow4_diff 3 1 (-1) (-2) lamH ε with
    ⟨hv0, hv1, h2sp, hs4, hr_eq, hdx0, hdx1⟩
  rcases row4_mul_pertAhat H₀ ε with ⟨hx00, hx01, hx10, hx11⟩
  simp only [H₀, mkRow4_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hx00 hx01 hx10 hx11
  set X := H₀ * Ahat; set s := ‖X‖ ^ 2 + 4; set p := ‖X * (targetMatrix 2 2)ᵀ‖ ^ 2
  set r₀ := X 0 (0, 0) + X 0 (0, 1); set r₁ := X 0 (1, 0) + X 0 (1, 1)
  have hs_lt : s < 20 := by dsimp [s]; rw [frob_norm_sq_1x4, hx00, hx01, hx10, hx11]; nlinarith
  have hr_gt : 6 < r₀ - r₁ := by dsimp only [r₀, r₁, X, Ahat, H₀]; rw [hr_eq]; linarith
  have h2sp_gt : 8 < 2 * s - p := by
    dsimp only [s, p, X, Ahat, H₀]; rw [h2sp, hdx0, hdx1]; nlinarith [sq_pos_of_pos hε_pos]
  have hquot_gt : (3 / 100 : ℝ) * ε < ε * (r₀ - r₁) * (2 * s - p) / (4 * s ^ 2) :=
    (lt_div_iff₀ (by positivity)).mpr <| by
      nlinarith only [show 4 * s ^ 2 < 1600 by nlinarith only [hs4, hs_lt],
        show 48 < (r₀ - r₁) * (2 * s - p) by nlinarith only [hr_gt, h2sp_gt], hε_pos]
  have hdW : HasDerivAt (fun s' ↦ (sigmaW (γ s' H₀)).trace)
      ((4 : ℝ)⁻¹ * (ε * (r₀ - r₁) * (2 * s - p) / (4 * s ^ 2) - 5 * lamH)) 0 := by
    refine (hasDerivAt_sigmaW_trace_d1 hd0).congr_deriv ?_
    rw [Flow.map_zero_apply]; dsimp only [f, Ahat, H₀]; rw [hv0, hv1]
    simp only [mkRow4_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  obtain ⟨T, hT, hlt⟩ := exists_pos_Ioo_pos (hdW.sub_const _) (sub_self _)
    (by linarith only [hquot_gt, hlam_le, hε_pos])
  exact ⟨T, hT, fun t ht ↦ by simpa [Flow.map_zero_apply] using sub_pos.mp (hlt t ht)⟩

/-- Disproof with a fixed collapsed initial matrix `H₀ = !![1, 1, -1, -1]`: for EVERY
`lamH ∈ (0, α)` and EVERY small `ε ∈ (0, min (E_bound / 4) 1)`, `Tr(Σ_W)` and `NC̃_1`
immediately increase from `0`. -/
theorem thm_grad_flow_disproof_fixed_collapsed_H0 :
    let H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := mkRow4 1 1 (-1) (-1)
    IsCollapsed H₀ ∧ sigmaW H₀ = 0 ∧ sigmaB H₀ ≠ 0 ∧
      ∀ α > 0, ∀ E_bound > 0, ∀ lamH ∈ Set.Ioo 0 α, ∀ ε ∈ Set.Ioo 0 (min (E_bound / 4) 1),
        let E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := ε • pertE1
        Eᵀ = E ∧ E ≠ 0 ∧ (0 < ‖E‖ ∧ ‖E‖ < E_bound) ∧
          (0 < ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ∧
            ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ < E_bound) ∧
          ∃ T > 0, (∃ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
              (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1)) ∧
            ∀ γ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ), γ.IsNegativeGradient
                (gufmCentralRisk (expSSBMNormAdj 2 (99 / 100) (1 / 100) + E) lamH 1) →
              ∀ t ∈ Set.Ioo 0 T, 0 = (sigmaW H₀).trace ∧
                  (sigmaW H₀).trace < (sigmaW (γ t H₀)).trace ∧
                  0 = nc1Tilde H₀ ∧ nc1Tilde H₀ < nc1Tilde (γ t H₀) := by
  dsimp only; set H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := mkRow4 1 1 (-1) (-1)
  obtain ⟨hcol, htrW0, hW0, _, hB0⟩ := mkRow4_collapsed_props zero_lt_one
  refine ⟨hcol, hW0, hB0, fun α _ E_bound _ lamH _ ε ⟨hε_pos, _⟩ ↦ ?_⟩
  set E := ε • pertE1; set Ahat := expSSBMNormAdj 2 (99 / 100) (1 / 100) + E
  rcases smul_pertE1_bounds (E_bound := E_bound) hε_pos
    (by linarith [min_le_left (E_bound / 4) 1]) with ⟨hEt, hE_ne, hEf, hEo⟩
  refine ⟨hEt, hE_ne, hEf, hEo, negGradFlow_witness Ahat lamH H₀
    (fun M ↦ 0 = (sigmaW H₀).trace ∧ (sigmaW H₀).trace < (sigmaW M).trace ∧
      0 = nc1Tilde H₀ ∧ nc1Tilde H₀ < nc1Tilde M) fun hf hd0 ↦ ?_⟩
  obtain ⟨T, hT, hPT⟩ := collapsed_row4_pert_increase zero_lt_one hε_pos hf hd0
  exact ⟨T, hT, fun t ht ↦ let ⟨hW, hnc, _⟩ := hPT t ht
    ⟨htrW0.symm, hW, by rw [nc1Tilde_def, htrW0, zero_div], hnc⟩⟩

/-! ### 5. Non-Vacuity of Sound `E = 0` Evolution and Perturbed Flow Hypotheses -/

/-- Non-vacuity witness showing the hypotheses of `sound_grad_flow_E_zero_evolution` and the
perturbed `E ≠ 0` gradient-flow setup are jointly satisfiable on a genuine
`Fin 1 × (Fin 2 × Fin 2)` matrix and symmetric traceless perturbation `E`. -/
theorem grad_flow_standing_hypotheses_nonempty :
    let p : ℝ := 99 / 100; let q : ℝ := 1 / 100; let lamW2 : ℝ := 1; let lamH : ℝ := 1 / 1000
    let H₀ : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := mkRow4 1 0 0 (-1)
    let E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 1000 : ℝ) • pertE1
    let A0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := expSSBMNormAdj 2 p q
    0 < p + q ∧ p ≠ q ∧ 0 < lamW2 ∧ 0 < lamH ∧ sigmaW H₀ ≠ 0 ∧ sigmaB H₀ ≠ 0 ∧ Eᵀ = E ∧ E ≠ 0 ∧
      0 < ‖E‖ ∧ 0 < ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ∧
      2 * lamH < ((p - q) / (p + q)) ^ 2 *
        (covMtilde_isHermitian (d := 1) (n := 2) (p := p) (q := q) (lamW2 := lamW2)
          Nat.two_pos zero_lt_one (by norm_num) H₀).eigenvalues₀
          ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      (∃ γ₀ : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        γ₀.IsNegativeGradient (gufmCentralRisk A0 lamH lamW2) ∧
        deriv (fun t ↦ (sigmaW (γ₀ t H₀)).trace) 0 < 0 ∧
        0 < deriv (fun t ↦ (sigmaB (γ₀ t H₀)).trace) 0 ∧
        deriv (fun t ↦ nc1Tilde (γ₀ t H₀)) 0 < 0) ∧
      (∃ γ_E : Flow ℝ (Matrix (Fin 1) (Fin 2 × Fin 2) ℝ),
        γ_E.IsNegativeGradient (gufmCentralRisk (A0 + E) lamH lamW2) ∧
        HasDerivAt (fun t ↦ γ_E t H₀) (-∇ (gufmCentralRisk (A0 + E) lamH lamW2) H₀) 0) := by
  dsimp only; set p : ℝ := 99 / 100; set q : ℝ := 1 / 100; set lamW2 : ℝ := 1
  set lamH : ℝ := 1 / 1000; set H₀ := mkRow4 1 0 0 (-1)
  set E := (1 / 1000 : ℝ) • pertE1; set A0 := expSSBMNormAdj 2 p q
  have hW0 : sigmaW H₀ ≠ 0 := fun h ↦ by
    have ht := congrArg Matrix.trace h; simp [sigmaW_trace_d1_eq, H₀] at ht
  have hB0 : sigmaB H₀ ≠ 0 := fun h ↦ by
    have ht := congrArg Matrix.trace h; simp [sigmaB_trace_d1_eq, H₀] at ht
  rcases smul_pertE1_bounds (ε := 1 / 1000) (E_bound := 1) (by norm_num) (by norm_num) with
    ⟨hEt, hE_ne, ⟨hEf, _⟩, ⟨hEo, _⟩⟩; obtain ⟨_, _, hMt, _⟩ := covMtilde_mkRow4_sym 1 0
  set hM_herm := covMtilde_isHermitian (d := 1) (n := 2) (p := p) (q := q) (lamW2 := lamW2)
    Nat.two_pos zero_lt_one (by norm_num) H₀
  have hbound : 2 * lamH < ((p - q) / (p + q)) ^ 2 * hM_herm.eigenvalues₀
      ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hle := hM_herm.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e
    rw [show ‖e‖ ^ 2 = 1 by rw [EuclideanSpace.norm_sq_eq]; simp [e], mul_one,
      show ⟪e, (covMtilde 2 p q lamW2 H₀).toEuclideanLin e⟫_ℝ = 4 / ((49 / 50 : ℝ) ^ 2 + 4) ^ 2 by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, dotProduct,
          show covMtilde 2 p q lamW2 H₀ = (4 / ((49 / 50 : ℝ) ^ 2 + 4) ^ 2) • 1 by
            simpa [p, q, lamW2, H₀] using hMt]] at hle
    rw [show ((p - q) / (p + q)) ^ 2 = (49 / 50 : ℝ) ^ 2 by dsimp [p, q]; norm_num]
    nlinarith [(by norm_num : (4 / 25 : ℝ) < 4 / ((49 / 50 : ℝ) ^ 2 + 4) ^ 2).trans_le
      (by simpa using hle : 4 / ((49 / 50 : ℝ) ^ 2 + 4) ^ 2 ≤ hM_herm.eigenvalues₀
        ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)]
  obtain ⟨_, hf0⟩ := lipschitzWith_grad_gufmCentralRisk A0 lamH
  set γ₀ := TauCeti.negativeGradientFlow (gufmCentralRisk (d := 1) A0 lamH lamW2) hf0
  have hd0 : HasDerivAt (fun t ↦ γ₀ t H₀)
      (-∇ (gufmCentralRisk (d := 1) A0 lamH lamW2) (γ₀ 0 H₀)) 0 := by
    simpa [γ₀, Flow.map_zero_apply] using
      hasDerivAt_negGradFlow_zero_matrix (gufmCentralRisk (d := 1) A0 lamH lamW2) hf0 H₀
  have hev := sound_grad_flow_E_zero_evolution (d := 1) (n := 2) (p := p) (q := q)
    (lamW2 := lamW2) (lamH := lamH) Nat.two_pos (by norm_num) (by norm_num) zero_lt_one
    (by norm_num) hd0 (by simpa [Flow.map_zero_apply] using hbound)
    (by simpa [Flow.map_zero_apply] using hW0) (by simpa [Flow.map_zero_apply] using hB0)
  obtain ⟨_, hfE⟩ := lipschitzWith_grad_gufmCentralRisk (A0 + E) lamH
  exact ⟨by norm_num, by norm_num, zero_lt_one, by norm_num, hW0, hB0, hEt, hE_ne, hEf, hEo,
    hbound, ⟨γ₀, TauCeti.isNegativeGradient_negativeGradientFlow _ hf0, hev⟩,
    ⟨_, TauCeti.isNegativeGradient_negativeGradientFlow _ hfE,
      hasDerivAt_negGradFlow_zero_matrix _ hfE H₀⟩⟩

end PerturbationDisproofs

end Papers.arxiv_2307_01951
