module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Akihiro Narimatsu, "A Spectral
   Analysis of The Correlated Random Walk", arXiv:2310.20220, https://arxiv.org/abs/2310.20220.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_20220.Jacobi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Invariant Two-Dimensional Subspaces and Linear Dependence Criterion

This module formalizes the first half of Section 4.1 (including `Assumption 4.1`, `Eq. (2)`,
`Lemma 4.2`, and the Jacobi spectral bounds `-1 ≤ λ_m < 1`, `λ_n = -1`) of Ide and Narimatsu
(`arXiv:2310.20220v1`).

## Main declarations

- `Papers.arxiv_2310_20220.CRWPath.IsIsospectralCoin`: Isospectral coin assumption
  (`Assumption 4.1`).
- `Papers.arxiv_2310_20220.CRWPath.modeVecA`, `CRWPath.modeVecB`: Mode vectors `a_m`, `b_m`.
- `Papers.arxiv_2310_20220.CRWPath.evolOp_mulVec_modeVecA`,
  `Papers.arxiv_2310_20220.CRWPath.evolOp_mulVec_modeVecB`: Action of `U` on `a_m, b_m`
  (`Eq. (2)`).
- `Papers.arxiv_2310_20220.CRWPath.not_linearIndependent_modeVecA_modeVecB_iff`: Linear
  dependence characterization (`Lemma 4.2`).
- `Papers.arxiv_2310_20220.CRWPath.abs_jacobiEigVal_le_one`,
  `Papers.arxiv_2310_20220.CRWPath.jacobiEigVal_lt_one`,
  `Papers.arxiv_2310_20220.CRWPath.jacobiEigVal_last_eq_neg_one`: Bounds `-1 ≤ λ_m < 1` and
  `λ_n = -1`.

## Source correspondence

Corresponds to `main.tex` (Section 4 and Section 4.1, lines 198–273):
- `Assumption 4.1` (lines 200–206): `CRWPath.IsIsospectralCoin`.
- `Eq. (2)` (lines 210–230): `CRWPath.modeVecA`, `CRWPath.modeVecB`,
  `evolOp_mulVec_modeVecA`, `evolOp_mulVec_modeVecB`.
- `Lemma 4.2` (lines 232–267): `CRWPath.not_linearIndependent_modeVecA_modeVecB_iff`.

## Formalization Notes

In `Lemma 4.2` (`main.tex` line 233), the statement prints `\lambda_{n+1} = -1` instead of
`\lambda_m = -1` (since `\lambda_{n+1} = -1` holds unconditionally); see
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_20220

noncomputable section

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-! ### 1. Isospectral Coin Assumption (`Assumption 4.1`) -/

/-- **Assumption 4.1**: All local coin matrices `C_x` have the same second
eigenvalue `ν_2 = p_{x,L} - p_{x,R}`. -/
def IsIsospectralCoin : Prop :=
  ∀ x : Fin (n + 1), w.nu2 x = w.nu2 0

/-- Definitional characterization of `CRWPath.IsIsospectralCoin`. -/
theorem isIsospectralCoin_def :
    w.IsIsospectralCoin ↔ ∀ x : Fin (n + 1), w.nu2 x = w.nu2 0 := by rfl

/-- The common second coin eigenvalue `ν_2` under `IsIsospectralCoin`. -/
def nu2Const : ℝ := w.nu2 0

/-- Definitional expansion of `CRWPath.nu2Const`. -/
theorem nu2Const_def : w.nu2Const = w.nu2 0 := by rfl

theorem nu2_eq_nu2Const {w : CRWPath n} (hiso : w.IsIsospectralCoin) (x : Fin (n + 1)) :
    w.nu2 x = w.nu2Const :=
  hiso x

theorem nu2Const_ne_zero : w.nu2Const ≠ 0 := w.nu2_ne_zero 0

theorem abs_nu2Const_lt_one : |w.nu2Const| < 1 := w.abs_nu2_lt_one 0

theorem neg_one_lt_nu2Const : -1 < w.nu2Const := w.neg_one_lt_nu2 0

theorem nu2Const_lt_one : w.nu2Const < 1 := w.nu2_lt_one 0

theorem one_sub_nu2Const_pos : 0 < 1 - w.nu2Const := w.one_sub_nu2_pos 0

theorem one_sub_nu2Const_ne_zero : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2_ne_zero 0

/-! ### 2. Mode Vectors `a_m`, `b_m = S a_m` and Action of `U` (`Eq. (2)`) -/

/-- Mode vector `a_m = ∑_{x=0}^n v_m(x) (|x⟩ ⊗ |w_2⟩)` in `StateSpace n`
(line 212 of `main.tex`). -/
def modeVecA (m : Fin (n + 1)) : StateSpace n :=
  tensorState (w.jacobiEigVec m) (fun _ ↦ rightEig2)

/-- Definitional expansion of `CRWPath.modeVecA`. -/
theorem modeVecA_def (m : Fin (n + 1)) :
    w.modeVecA m = tensorState (w.jacobiEigVec m) (fun _ ↦ rightEig2) := by rfl

/-- Shifted mode vector `b_m = S a_m` in `StateSpace n` (line 214 of `main.tex`). -/
def modeVecB (m : Fin (n + 1)) : StateSpace n :=
  shiftOp n *ᵥ w.modeVecA m

/-- Definitional expansion of `CRWPath.modeVecB`. -/
theorem modeVecB_def (m : Fin (n + 1)) :
    w.modeVecB m = shiftOp n *ᵥ w.modeVecA m := by rfl

@[simp]
theorem modeVecA_apply (m : Fin (n + 1)) (x : Fin (n + 1)) (j : CoinDir) :
    w.modeVecA m (x, j) = w.jacobiEigVec m x * rightEig2 j := by
  rw [modeVecA_def, tensorState_apply]

@[simp]
theorem modeVecB_apply (m : Fin (n + 1)) (s : Fin (n + 1) × CoinDir) :
    w.modeVecB m s = w.modeVecA m (shiftStep n s) :=
  shiftOp_mulVec n (w.modeVecA m) s

theorem modeVecA_dot_modeVecA (m : Fin (n + 1)) :
    w.modeVecA m ⬝ᵥ w.modeVecA m = 1 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoin : ∑ j : CoinDir, rightEig2 j * rightEig2 j = 1 := by
    rw [sum_coinDir]
    simp only [rightEig2_L, rightEig2_R]
    rw [← sq, ← sq, div_pow, one_pow, neg_div, neg_sq, div_pow, one_pow, hs2]
    norm_num
  rw [dotProduct, Fintype.sum_prod_type]
  calc ∑ x : Fin (n + 1), ∑ j : CoinDir, w.modeVecA m (x, j) * w.modeVecA m (x, j)
      = ∑ x : Fin (n + 1), (w.jacobiEigVec m x) ^ 2 *
          (∑ j : CoinDir, rightEig2 j * rightEig2 j) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [modeVecA_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ x : Fin (n + 1), (w.jacobiEigVec m x) ^ 2 := by simp [hcoin]
    _ = 1 := w.sum_sq_jacobiEigVec m

theorem modeVecB_dot_modeVecB (m : Fin (n + 1)) :
    w.modeVecB m ⬝ᵥ w.modeVecB m = 1 := by
  rw [modeVecB, dotProduct_shiftOp_mulVec, w.modeVecA_dot_modeVecA]

theorem modeVecA_ne_zero (m : Fin (n + 1)) : w.modeVecA m ≠ 0 := by
  intro h0
  have h1 := w.modeVecA_dot_modeVecA m
  simp [h0] at h1

theorem modeVecB_ne_zero (m : Fin (n + 1)) : w.modeVecB m ≠ 0 := by
  intro h0
  have h1 := w.modeVecB_dot_modeVecB m
  simp [h0] at h1

/-- `C a_m = ν_2 a_m` under `Assumption 4.1` (line 218 of `main.tex`). -/
theorem coinOp_mulVec_modeVecA {w : CRWPath n} (hiso : w.IsIsospectralCoin) (m : Fin (n + 1)) :
    w.coinOp *ᵥ w.modeVecA m = w.nu2Const • w.modeVecA m := by
  ext ⟨x, j⟩
  rw [w.coinOp_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [modeVecA_apply]
  have hrow := congrFun (w.coinMat_mulVec_rightEig2 x) j
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  have hnu : w.nu2 x = w.nu2Const := hiso x
  calc ∑ k : CoinDir, w.coinMat x j k * (w.jacobiEigVec m x * rightEig2 k)
      = w.jacobiEigVec m x * ∑ k : CoinDir, w.coinMat x j k * rightEig2 k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = w.jacobiEigVec m x * (w.nu2 x * rightEig2 j) := by rw [hrow]
    _ = w.nu2Const * (w.jacobiEigVec m x * rightEig2 j) := by rw [hnu]; ring

/-- `U a_m = ν_2 b_m` under `Assumption 4.1` (line 218 of `main.tex`). -/
theorem evolOp_mulVec_modeVecA {w : CRWPath n} (hiso : w.IsIsospectralCoin) (m : Fin (n + 1)) :
    w.evolOp *ᵥ w.modeVecA m = w.nu2Const • w.modeVecB m := by
  rw [w.evolOp_mulVec, coinOp_mulVec_modeVecA hiso, Matrix.mulVec_smul, modeVecB]

/-- `C b_m = (1 - ν_2) λ_m a_m + b_m` under `Assumption 4.1` (line 218 of `main.tex`). -/
theorem coinOp_mulVec_modeVecB {w : CRWPath n} (hiso : w.IsIsospectralCoin) (m : Fin (n + 1)) :
    w.coinOp *ᵥ w.modeVecB m =
      ((1 - w.nu2Const) * w.jacobiEigVal m) • w.modeVecA m + w.modeVecB m := by
  ext ⟨x, j⟩
  rw [w.coinOp_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, modeVecA_apply]
  have hinner : ∑ k : CoinDir, (-w.leftEig2 x k) * w.modeVecB m (x, k) =
      w.jacobiEigVal m * w.jacobiEigVec m x := by
    have h1 : (tensorState (Pi.single x 1) (fun z ↦ -w.leftEig2 z)) ⬝ᵥ w.modeVecB m =
        ∑ k : CoinDir, (-w.leftEig2 x k) * w.modeVecB m (x, k) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [tensorState_apply]
      · intro y _ hyx
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [tensorState_apply, hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have h2 : w.modeVecB m =
        ∑ y : Fin (n + 1), w.jacobiEigVec m y •
          (shiftOp n *ᵥ tensorState (Pi.single y 1) (fun _ ↦ rightEig2)) := by
      have ha : w.modeVecA m =
          ∑ y : Fin (n + 1), w.jacobiEigVec m y •
            tensorState (Pi.single y 1) (fun _ ↦ rightEig2) := by
        ext ⟨z, k⟩
        simp only [modeVecA_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          tensorState_apply]
        rw [Finset.sum_eq_single z]
        · simp
        · intro y _ hyz; simp [hyz]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      rw [modeVecB, ha, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mulVec_smul]
    rw [← h1, h2, dotProduct_sum]
    have hrow := congrFun (w.jacobiMat_mulVec_jacobiEigVec m) x
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    calc ∑ y : Fin (n + 1),
          (tensorState (Pi.single x 1) (fun z ↦ -w.leftEig2 z)) ⬝ᵥ
            (w.jacobiEigVec m y •
              (shiftOp n *ᵥ tensorState (Pi.single y 1) (fun _ ↦ rightEig2)))
        = ∑ y : Fin (n + 1), w.jacobiEigVec m y * w.jacobiMat x y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul, w.inner_negLeftEig2_shiftOp_rightEig2]
      _ = ∑ y : Fin (n + 1), w.jacobiMat x y * w.jacobiEigVec m y := by
          refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      _ = w.jacobiEigVal m * w.jacobiEigVec m x := hrow
  have hdecomp := w.coinMat_eq_rankOne_add_one x
  have hnu : w.nu2 x = w.nu2Const := hiso x
  calc ∑ k : CoinDir, w.coinMat x j k * w.modeVecB m (x, k)
      = ∑ k : CoinDir,
          ((1 - w.nu2Const) * rightEig2 j * (-w.leftEig2 x k) +
            (if j = k then 1 else 0)) * w.modeVecB m (x, k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hent := congrFun (congrFun hdecomp j) k
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply,
          Matrix.one_apply, smul_eq_mul, hnu] at hent
        rw [hent]
        ring
    _ = ∑ k : CoinDir,
          ((1 - w.nu2Const) * rightEig2 j * (-w.leftEig2 x k) * w.modeVecB m (x, k) +
            (if j = k then 1 else 0) * w.modeVecB m (x, k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 - w.nu2Const) * rightEig2 j *
          (∑ k : CoinDir, (-w.leftEig2 x k) * w.modeVecB m (x, k)) +
        ∑ k : CoinDir, (if j = k then 1 else 0) * w.modeVecB m (x, k) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = (1 - w.nu2Const) * rightEig2 j * (w.jacobiEigVal m * w.jacobiEigVec m x) +
          w.modeVecB m (x, j) := by
        rw [hinner, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = (1 - w.nu2Const) * w.jacobiEigVal m * (w.jacobiEigVec m x * rightEig2 j) +
          w.modeVecB m (x, j) := by ring

/-- **Equation (2)**: `U b_m = a_m + (1 - ν_2) λ_m b_m` under
`Assumption 4.1`. -/
theorem evolOp_mulVec_modeVecB {w : CRWPath n} (hiso : w.IsIsospectralCoin) (m : Fin (n + 1)) :
    w.evolOp *ᵥ w.modeVecB m =
      w.modeVecA m + ((1 - w.nu2Const) * w.jacobiEigVal m) • w.modeVecB m := by
  have hS : shiftOp n *ᵥ w.modeVecB m = w.modeVecA m := by
    rw [modeVecB, Matrix.mulVec_mulVec, shiftOp_mul_self, Matrix.one_mulVec]
  rw [w.evolOp_mulVec, coinOp_mulVec_modeVecB hiso, Matrix.mulVec_add, Matrix.mulVec_smul, hS]
  change ((1 - w.nu2Const) * w.jacobiEigVal m) • w.modeVecB m + w.modeVecA m = _
  rw [add_comm]

/-! ### 3. Inner Product `(a_m, b_m)`, `Lemma 4.2`, and Bounds on `λ_m` -/

/-- Exact formula `(a_m, b_m) = -∑_{x=1}^n v_m(x-1) v_m(x) + (v_m(0)^2 + v_m(n)^2) / 2`
(line 239 of `main.tex`). -/
theorem modeVecA_dot_modeVecB (m : Fin (n + 1)) :
    w.modeVecA m ⬝ᵥ w.modeVecB m =
      -(∑ k : Fin n, w.jacobiEigVec m ⟨k.1, by omega⟩ * w.jacobiEigVec m ⟨k.1 + 1, by omega⟩) +
        ((w.jacobiEigVec m 0) ^ 2 + (w.jacobiEigVec m ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2 := by
  have hn_pos : 0 < n := w.hn
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v := w.jacobiEigVec m
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← sq, div_pow, one_pow, hs2]
  have hleft : ∑ x : Fin (n + 1), w.modeVecA m (x, .L) * w.modeVecB m (x, .L) =
      (v 0) ^ 2 / 2 -
        (∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by
    rw [Fin.sum_univ_succ]
    have h0 : w.modeVecA m (0, .L) * w.modeVecB m (0, .L) = (v 0) ^ 2 / 2 := by
      simp only [modeVecA_apply, modeVecB_apply, shiftStep_L_of_not_pos 0 (Nat.lt_irrefl 0),
        rightEig2_L, v]
      calc v 0 * (1 / Real.sqrt 2) * (v 0 * (1 / Real.sqrt 2))
          = (v 0) ^ 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = (v 0) ^ 2 / 2 := by rw [hhalf]; ring
    have htail : ∑ k : Fin n, w.modeVecA m (k.succ, .L) * w.modeVecB m (k.succ, .L) =
        -(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkpos : 0 < (k.succ : Fin (n + 1)).1 := Nat.succ_pos k.1
      simp only [modeVecA_apply, modeVecB_apply, shiftStep_L_of_pos _ hkpos, rightEig2_L,
        rightEig2_R, Fin.val_succ, Nat.add_sub_cancel, v]
      calc v ⟨k.1 + 1, by omega⟩ * (1 / Real.sqrt 2) *
              (v ⟨k.1, by omega⟩ * (-1 / Real.sqrt 2))
          = -(v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) *
              ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = -(v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by rw [hhalf]; ring
    rw [h0, htail]; ring
  have hright : ∑ x : Fin (n + 1), w.modeVecA m (x, .R) * w.modeVecB m (x, .R) =
      (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 / 2 -
        (∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : w.modeVecA m (Fin.last n, .R) * w.modeVecB m (Fin.last n, .R) =
        (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 / 2 := by
      have hnotlt : ¬ (Fin.last n).1 < n := Nat.lt_irrefl n
      rw [modeVecA_apply, modeVecB_apply, shiftStep_R_of_not_lt (Fin.last n) hnotlt]
      simp only [modeVecA_apply, rightEig2_R, Fin.last, v]
      calc v ⟨n, Nat.lt_succ_self n⟩ * (-1 / Real.sqrt 2) *
              (v ⟨n, Nat.lt_succ_self n⟩ * (-1 / Real.sqrt 2))
          = (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 / 2 := by rw [hhalf]; ring
    have hinit : ∑ k : Fin n, w.modeVecA m (k.castSucc, .R) * w.modeVecB m (k.castSucc, .R) =
        -(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hklt : (k.castSucc : Fin (n + 1)).1 < n := k.2
      simp only [modeVecA_apply, modeVecB_apply, shiftStep_R_of_lt _ hklt, rightEig2_L,
        rightEig2_R, Fin.val_castSucc, v]
      calc v ⟨k.1, by omega⟩ * (-1 / Real.sqrt 2) *
              (v ⟨k.1 + 1, by omega⟩ * (1 / Real.sqrt 2))
          = -(v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) *
              ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = -(v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) / 2 := by rw [hhalf]; ring
    rw [hlast, hinit]; ring
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [sum_coinDir]
  rw [Finset.sum_add_distrib, hleft, hright]
  ring

/-- Triangle + Cauchy-Schwarz + AM-GM bound `|(a_m, b_m)| ≤ 1` (`Eq. (4)`). -/
theorem abs_modeVecA_dot_modeVecB_le_one (m : Fin (n + 1)) :
    |w.modeVecA m ⬝ᵥ w.modeVecB m| ≤ 1 := by
  let v := w.jacobiEigVec m
  have hsum_sq : ∑ x : Fin (n + 1), (v x) ^ 2 = 1 := w.sum_sq_jacobiEigVec m
  have hsum0 : ∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2 =
      1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 := by
    have h := Fin.sum_univ_castSucc (fun x : Fin (n + 1) ↦ (v x) ^ 2)
    rw [hsum_sq] at h
    exact by linarith [show ∑ k : Fin n, (v k.castSucc) ^ 2 =
      ∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2 from rfl,
      show (v (Fin.last n)) ^ 2 = (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 from rfl]
  have hsum1 : ∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2 = 1 - (v 0) ^ 2 := by
    have h := Fin.sum_univ_succ (fun x : Fin (n + 1) ↦ (v x) ^ 2)
    rw [hsum_sq] at h
    exact by linarith [show ∑ k : Fin n, (v k.succ) ^ 2 =
      ∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2 from rfl]
  have hcs_sq : (∑ k : Fin n, |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩|) ^ 2 ≤
      (∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2) * (∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2) := by
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun k ↦ |v ⟨k.1, by omega⟩|) (fun k ↦ |v ⟨k.1 + 1, by omega⟩|))
  have hamgm : (∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2) * (∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2) ≤
      (1 - ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2) ^ 2 := by
    rw [hsum0, hsum1]
    nlinarith [sq_nonneg ((v 0) ^ 2 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2)]
  have hnonneg_rhs : 0 ≤ 1 - ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2 := by
    have h0le : (v 0) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun x : Fin (n + 1) ↦ (v x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))
      linarith
    have hnle : (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun x : Fin (n + 1) ↦ (v x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)
      linarith
    linarith
  have hprod_le : ∑ k : Fin n, |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩| ≤
      1 - ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2 := by
    have hnn : 0 ≤ ∑ k : Fin n, |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩| :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [le_trans hcs_sq hamgm]
  have habs_tri : |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| ≤
      ∑ k : Fin n, |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩| := by
    rw [abs_neg]
    simpa only [abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun k : Fin n ↦ v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)
        Finset.univ)
  have hend_nn : 0 ≤ ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2 := by
    linarith [sq_nonneg (v 0), sq_nonneg (v ⟨n, Nat.lt_succ_self n⟩)]
  rw [w.modeVecA_dot_modeVecB]
  calc |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) +
          ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2|
      ≤ |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| +
          |((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2| := abs_add_le _ _
    _ = |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| +
          ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2 := by
        rw [abs_of_nonneg hend_nn]
    _ ≤ 1 := by linarith

/-- Alternating normalized vector `x ↦ (-1)^x / √(n + 1)` in `ℝ^{n+1}` (`Eq. (7)`). -/
def altJacobiVec (n : ℕ) (x : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ x.1 / Real.sqrt (n + 1)

/-- Definitional expansion of `altJacobiVec`. -/
theorem altJacobiVec_def (n : ℕ) (x : Fin (n + 1)) :
    altJacobiVec n x = (-1 : ℝ) ^ x.1 / Real.sqrt (n + 1) := by rfl

theorem sum_sq_altJacobiVec (n : ℕ) :
    ∑ x : Fin (n + 1), (altJacobiVec n x) ^ 2 = 1 := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hsq : ∀ x : Fin (n + 1), (altJacobiVec n x) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
    intro x
    dsimp [altJacobiVec]
    rw [div_pow, ← pow_mul, mul_comm x.1 2, pow_mul, neg_one_sq, one_pow,
      Real.sq_sqrt hn1.le, one_div]
  simp_rw [hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ hn1.ne'

theorem altJacobiVec_ne_zero (n : ℕ) : altJacobiVec n ≠ 0 := by
  intro h0
  have h1 := sum_sq_altJacobiVec n
  simp [h0] at h1

/-- `B` always has `-1` as an eigenvalue with eigenvector `altJacobiVec n` (line 267 of
`main.tex`). -/
theorem jacobiMat_mulVec_altJacobiVec :
    w.jacobiMat *ᵥ altJacobiVec n = -altJacobiVec n := by
  have hn_pos : 0 < n := w.hn
  ext x
  rw [w.jacobiMat_mulVec_apply, Pi.neg_apply]
  by_cases hx0 : 0 < x.1
  · by_cases hxn : x.1 < n
    · rw [dite_eq_left hx0, dite_eq_left hxn]
      have hq := w.qL_sub_qR_eq_sqrt_two x
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      simp only [altJacobiVec]
      have hp1 : (-1 : ℝ) ^ x.1 = -((-1 : ℝ) ^ (x.1 - 1)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx0.ne'
        simp [hk, pow_succ]
      have hp2 : (-1 : ℝ) ^ (x.1 + 1) = -((-1 : ℝ) ^ x.1) := by simp [pow_succ]
      rw [hp2, hp1]
      field_simp [hs2]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · have hxn_eq : x.1 = n := by have := x.2; omega
      have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hxn_eq
      rw [dite_eq_left hx0, dite_eq_right hxn]
      have hq := w.qL_sub_qR_eq_sqrt_two ⟨n, Nat.lt_succ_self n⟩
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      simp only [altJacobiVec, hxeq]
      have hp1 : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        simp [hk, pow_succ]
      rw [hp1]
      field_simp [hs2]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · have hx0_eq : x.1 = 0 := by omega
    have hxeq : x = 0 := Fin.ext hx0_eq
    have hxn : x.1 < n := by omega
    rw [dite_eq_right hx0, dite_eq_left hxn]
    have hq := w.qL_sub_qR_eq_sqrt_two 0
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [altJacobiVec, hxeq, Fin.val_zero, pow_zero, zero_add, pow_one]
    field_simp [hs2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Every eigenvalue `λ_m` of `B` satisfies `|λ_m| ≤ 1` (line 269 of `main.tex`). -/
theorem abs_jacobiEigVal_le_one (m : Fin (n + 1)) :
    |w.jacobiEigVal m| ≤ 1 := by
  let v := w.jacobiEigVec m
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x : Fin (n + 1) ↦ |v x|)
    Finset.univ_nonempty
  have hM_pos : 0 < |v x₀| := by
    rw [abs_pos]
    intro h0
    apply w.jacobiEigVec_ne_zero m
    ext x
    have hle := hx₀ x (Finset.mem_univ x)
    rw [h0, abs_zero, abs_nonpos_iff] at hle
    exact hle
  have hrow_le : |(w.jacobiMat *ᵥ v) x₀| ≤ |v x₀| := by
    rw [w.jacobiMat_mulVec_apply]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hq := w.qL_sub_qR_eq_sqrt_two x₀
    by_cases hx0 : 0 < x₀.1
    · by_cases hxn : x₀.1 < n
      · rw [dite_eq_left hx0, dite_eq_left hxn]
        have h1 : 0 < w.qL x₀ / Real.sqrt 2 := div_pos (w.qL_pos x₀) hs2_pos
        have h2 : 0 < -w.qR x₀ / Real.sqrt 2 := div_pos (w.neg_qR_pos x₀) hs2_pos
        have hm1 : |v ⟨x₀.1 - 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
        have hm2 : |v ⟨x₀.1 + 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
        calc |(w.qL x₀ / Real.sqrt 2) * v ⟨x₀.1 - 1, by omega⟩ +
                (-w.qR x₀ / Real.sqrt 2) * v ⟨x₀.1 + 1, by omega⟩|
            ≤ |(w.qL x₀ / Real.sqrt 2) * v ⟨x₀.1 - 1, by omega⟩| +
                |(-w.qR x₀ / Real.sqrt 2) * v ⟨x₀.1 + 1, by omega⟩| := abs_add_le _ _
          _ = (w.qL x₀ / Real.sqrt 2) * |v ⟨x₀.1 - 1, by omega⟩| +
                (-w.qR x₀ / Real.sqrt 2) * |v ⟨x₀.1 + 1, by omega⟩| := by
              rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
          _ ≤ (w.qL x₀ / Real.sqrt 2) * |v x₀| + (-w.qR x₀ / Real.sqrt 2) * |v x₀| := by
              gcongr
          _ = ((w.qL x₀ - w.qR x₀) / Real.sqrt 2) * |v x₀| := by ring
          _ = |v x₀| := by rw [hq, div_self hs2_pos.ne', one_mul]
      · have hxn_eq : x₀.1 = n := by have := x₀.2; omega
        have hx₀_eq : x₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hxn_eq
        rw [dite_eq_left hx0, dite_eq_right hxn]
        have h1 : 0 < w.qL x₀ / Real.sqrt 2 := div_pos (w.qL_pos x₀) hs2_pos
        have h2 : w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 < 0 :=
          div_neg_of_neg_of_pos (w.qR_neg _) hs2_pos
        have hm1 : |v ⟨x₀.1 - 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
        calc |(w.qL x₀ / Real.sqrt 2) * v ⟨x₀.1 - 1, by omega⟩ +
                (w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * v ⟨n, Nat.lt_succ_self n⟩|
            ≤ |(w.qL x₀ / Real.sqrt 2) * v ⟨x₀.1 - 1, by omega⟩| +
                |(w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * v ⟨n, Nat.lt_succ_self n⟩| :=
              abs_add_le _ _
          _ = (w.qL x₀ / Real.sqrt 2) * |v ⟨x₀.1 - 1, by omega⟩| +
                (-w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * |v ⟨n, Nat.lt_succ_self n⟩| := by
              rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_neg h2, neg_div]
          _ ≤ (w.qL x₀ / Real.sqrt 2) * |v x₀| +
                (-w.qR x₀ / Real.sqrt 2) * |v x₀| := by
              rw [← hx₀_eq]
              gcongr
          _ = ((w.qL x₀ - w.qR x₀) / Real.sqrt 2) * |v x₀| := by ring
          _ = |v x₀| := by rw [hq, div_self hs2_pos.ne', one_mul]
    · have hx0_eq : x₀.1 = 0 := by omega
      have hx₀_eq : x₀ = 0 := Fin.ext hx0_eq
      have hxn : x₀.1 < n := by have := w.hn; omega
      rw [dite_eq_right hx0, dite_eq_left hxn]
      have h1 : -w.qL 0 / Real.sqrt 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (w.qL_pos 0)) hs2_pos
      have h2 : 0 < -w.qR x₀ / Real.sqrt 2 := div_pos (w.neg_qR_pos x₀) hs2_pos
      have hm2 : |v ⟨x₀.1 + 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
      calc |(-w.qL 0 / Real.sqrt 2) * v 0 +
              (-w.qR x₀ / Real.sqrt 2) * v ⟨x₀.1 + 1, by omega⟩|
          ≤ |(-w.qL 0 / Real.sqrt 2) * v 0| +
              |(-w.qR x₀ / Real.sqrt 2) * v ⟨x₀.1 + 1, by omega⟩| := abs_add_le _ _
        _ = (w.qL 0 / Real.sqrt 2) * |v 0| +
              (-w.qR x₀ / Real.sqrt 2) * |v ⟨x₀.1 + 1, by omega⟩| := by
            rw [abs_mul, abs_mul, abs_of_neg h1, abs_of_pos h2]
            simp [neg_div]
        _ ≤ (w.qL x₀ / Real.sqrt 2) * |v x₀| + (-w.qR x₀ / Real.sqrt 2) * |v x₀| := by
            rw [← hx₀_eq]
            gcongr
        _ = ((w.qL x₀ - w.qR x₀) / Real.sqrt 2) * |v x₀| := by ring
        _ = |v x₀| := by rw [hq, div_self hs2_pos.ne', one_mul]
  have heig := congrFun (w.jacobiMat_mulVec_jacobiEigVec m) x₀
  rw [Pi.smul_apply, smul_eq_mul] at heig
  rw [heig, abs_mul] at hrow_le
  exact le_of_mul_le_mul_right (by simpa using hrow_le) hM_pos

/-- Strict upper bound `λ_m < 1` for every eigenvalue of `B` (line 363 and line 444 of
`main.tex`). -/
theorem jacobiEigVal_lt_one (m : Fin (n + 1)) :
    w.jacobiEigVal m < 1 := by
  refine lt_of_le_of_ne (abs_le.mp (w.abs_jacobiEigVal_le_one m)).2 ?_
  intro heq1
  let v := w.jacobiEigVec m
  have hv_eig : w.jacobiMat *ᵥ v = (1 : ℝ) • v := by
    rw [← heq1]; exact w.jacobiMat_mulVec_jacobiEigVec m
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x : Fin (n + 1) ↦ |v x|)
    Finset.univ_nonempty
  have hM_pos : 0 < |v x₀| := by
    rw [abs_pos]
    intro h0
    apply w.jacobiEigVec_ne_zero m
    ext x
    have hle := hx₀ x (Finset.mem_univ x)
    rw [h0, abs_zero, abs_nonpos_iff] at hle
    exact hle
  have hx₀_lt_n : x₀.1 < n := by
    by_contra hnotlt
    have hx₀n : x₀.1 = n := by have := x₀.2; omega
    have hx₀_eq : x₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hx₀n
    have hn_pos : 0 < n := w.hn
    have hrown := congrFun hv_eig ⟨n, Nat.lt_succ_self n⟩
    rw [w.jacobiMat_mulVec_apply, dite_eq_left (by dsimp; omega),
      dite_eq_right (by dsimp; omega), Pi.smul_apply, one_smul] at hrown
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hqn := w.qL_sub_qR_eq_sqrt_two ⟨n, Nat.lt_succ_self n⟩
    have hqLn : 0 < w.qL ⟨n, Nat.lt_succ_self n⟩ := w.qL_pos _
    have hqRn : 0 < -w.qR ⟨n, Nat.lt_succ_self n⟩ := w.neg_qR_pos _
    have hcoeffn : w.qL ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 <
        1 - w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 := by
      have h1 : 1 - w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 =
          (Real.sqrt 2 - w.qR ⟨n, Nat.lt_succ_self n⟩) / Real.sqrt 2 := by
        rw [sub_div, div_self hs2_pos.ne']
      rw [h1]
      exact div_lt_div_of_pos_right (by linarith) hs2_pos
    have hreln : (1 - w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * v ⟨n, Nat.lt_succ_self n⟩ =
        (w.qL ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2) * v ⟨n - 1, by omega⟩ := by
      linarith
    have habsn := congrArg abs hreln
    have hpos_lhs : 0 < 1 - w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 := by
      have : w.qR ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 < 0 :=
        div_neg_of_neg_of_pos (w.qR_neg _) hs2_pos
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hpos_lhs, abs_of_pos (div_pos hqLn hs2_pos)] at habsn
    have hvn1_le : |v ⟨n - 1, by omega⟩| ≤ |v ⟨n, Nat.lt_succ_self n⟩| := by
      rw [← hx₀_eq]; exact hx₀ _ (Finset.mem_univ _)
    have hvn_pos : 0 < |v ⟨n, Nat.lt_succ_self n⟩| := by rwa [← hx₀_eq]
    have hposL : 0 < w.qL ⟨n, Nat.lt_succ_self n⟩ / Real.sqrt 2 := div_pos hqLn hs2_pos
    nlinarith
  have hmax_reach : ∀ k : ℕ, (hk : k ≤ x₀.1) → |v ⟨x₀.1 - k, by omega⟩| = |v x₀| := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hcur : |v ⟨x₀.1 - k, by omega⟩| = |v x₀| := ih (by omega)
      let y : Fin (n + 1) := ⟨x₀.1 - k, by omega⟩
      have hy_val : y.1 = x₀.1 - k := by rfl
      have hy_pos : 0 < y.1 := by rw [hy_val]; exact Nat.sub_pos_of_lt hk
      have hy_lt : y.1 < n := by rw [hy_val]; exact lt_of_le_of_lt (Nat.sub_le x₀.1 k) hx₀_lt_n
      have hrow := congrFun hv_eig y
      rw [w.jacobiMat_mulVec_apply, dite_eq_left hy_pos, dite_eq_left hy_lt,
        Pi.smul_apply, one_smul] at hrow
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have h1 : 0 < w.qL y / Real.sqrt 2 := div_pos (w.qL_pos y) hs2_pos
      have h2 : 0 < -w.qR y / Real.sqrt 2 := div_pos (w.neg_qR_pos y) hs2_pos
      have hsum1 : w.qL y / Real.sqrt 2 + (-w.qR y / Real.sqrt 2) = 1 := by
        have hq := w.qL_sub_qR_eq_sqrt_two y
        field_simp [hs2_pos.ne']
        linarith
      have hle_prev : |v ⟨y.1 - 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
      have hle_next : |v ⟨y.1 + 1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
      have htri : |v y| ≤ (w.qL y / Real.sqrt 2) * |v ⟨y.1 - 1, by omega⟩| +
          (-w.qR y / Real.sqrt 2) * |v ⟨y.1 + 1, by omega⟩| := by
        calc |v y| = |(w.qL y / Real.sqrt 2) * v ⟨y.1 - 1, by omega⟩ +
                (-w.qR y / Real.sqrt 2) * v ⟨y.1 + 1, by omega⟩| := by rw [← hrow]
          _ ≤ |(w.qL y / Real.sqrt 2) * v ⟨y.1 - 1, by omega⟩| +
                |(-w.qR y / Real.sqrt 2) * v ⟨y.1 + 1, by omega⟩| := abs_add_le _ _
          _ = (w.qL y / Real.sqrt 2) * |v ⟨y.1 - 1, by omega⟩| +
                (-w.qR y / Real.sqrt 2) * |v ⟨y.1 + 1, by omega⟩| := by
              rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
      have hy_eq : |v y| = |v x₀| := hcur
      have heq_prev : |v ⟨y.1 - 1, by omega⟩| = |v x₀| := by
        nlinarith [hsum1, hy_eq, htri, hle_prev, hle_next]
      have hidx : (⟨y.1 - 1, by omega⟩ : Fin (n + 1)) = ⟨x₀.1 - (k + 1), by omega⟩ := by
        ext; simp [y]; omega
      rwa [hidx] at heq_prev
  have hv0_max : |v 0| = |v x₀| := by
    have h := hmax_reach x₀.1 le_rfl
    have hidx : (⟨x₀.1 - x₀.1, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
    rwa [hidx] at h
  have hrow0 := congrFun hv_eig 0
  have hn_pos : 0 < n := w.hn
  rw [w.jacobiMat_mulVec_apply, dite_eq_right (by simp), dite_eq_left (by simp [hn_pos]),
    Pi.smul_apply, one_smul] at hrow0
  simp only [Fin.val_zero, zero_add] at hrow0
  rw [neg_div] at hrow0
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hq0 := w.qL_sub_qR_eq_sqrt_two 0
  have hqL0 : 0 < w.qL 0 := w.qL_pos 0
  have hqR0 : 0 < -w.qR 0 := w.neg_qR_pos 0
  have hcoeff1 : -w.qR 0 / Real.sqrt 2 < 1 + w.qL 0 / Real.sqrt 2 := by
    have h1 : 1 + w.qL 0 / Real.sqrt 2 = (Real.sqrt 2 + w.qL 0) / Real.sqrt 2 := by
      rw [add_div, div_self hs2_pos.ne']
    rw [h1]
    exact div_lt_div_of_pos_right (by linarith) hs2_pos
  have hrel0 : (1 + w.qL 0 / Real.sqrt 2) * v 0 =
      (-w.qR 0 / Real.sqrt 2) * v ⟨1, by omega⟩ := by
    linarith
  have habs0 := congrArg abs hrel0
  rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (div_pos hqR0 hs2_pos)] at habs0
  have hv1_le : |v ⟨1, by omega⟩| ≤ |v x₀| := hx₀ _ (Finset.mem_univ _)
  have hv0_pos : 0 < |v 0| := by linarith [hv0_max, hM_pos]
  have hposR : 0 < -w.qR 0 / Real.sqrt 2 := div_pos hqR0 hs2_pos
  nlinarith [hv0_max, hv0_pos, hv1_le, hcoeff1, habs0, hposR]

private lemma exists_jacobiEigVal_eq_of_symEigenvalue (i : Fin (n + 1)) :
    ∃ m : Fin (n + 1), w.jacobiEigVal m = w.symJacobiMat_isHermitian.eigenvalues i := by
  let ev := w.symJacobiMat_isHermitian.eigenvalues i
  have hev : ev ∈ w.symEigFinset := by
    rw [symEigFinset_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let k : Fin (n + 1) := (w.symEigFinset.orderIsoOfFin w.card_symEigFinset).symm ⟨ev, hev⟩
  refine ⟨⟨n - k.1, by omega⟩, ?_⟩
  have hk_idx : (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k := by ext; simp; omega
  rw [jacobiEigVal_def, hk_idx]
  exact congrArg Subtype.val
    ((w.symEigFinset.orderIsoOfFin w.card_symEigFinset).apply_symm_apply ⟨ev, hev⟩)

/-- The minimum eigenvalue `λ_n` of `B` equals `-1` (line 269 of `main.tex`). -/
theorem jacobiEigVal_last_eq_neg_one :
    w.jacobiEigVal ⟨n, Nat.lt_succ_self n⟩ = -1 := by
  have hex : ∃ m : Fin (n + 1), w.jacobiEigVal m = -1 := by
    have heig_B : ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ w.jacobiMat *ᵥ v = (-1 : ℝ) • v :=
      ⟨altJacobiVec n, altJacobiVec_ne_zero n, by simpa using w.jacobiMat_mulVec_altJacobiVec⟩
    obtain ⟨u, hu0, hu⟩ := (w.hasEigenvalue_jacobiMat_iff_symJacobiMat (-1)).mp heig_B
    by_contra hnone
    push Not at hnone
    have hall_ne : ∀ i : Fin (n + 1), w.symJacobiMat_isHermitian.eigenvalues i ≠ -1 := by
      intro i hi
      obtain ⟨m, hm⟩ := exists_jacobiEigVal_eq_of_symEigenvalue w i
      exact hnone m (hm.trans hi)
    generalize hH : w.symJacobiMat_isHermitian = H at hall_ne
    let uE : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 u
    have hcoord_zero : ∀ i : Fin (n + 1), H.eigenvectorBasis.repr uE i = 0 := by
      intro i
      have h1 : (H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ (w.symJacobiMat *ᵥ u) =
          H.eigenvalues i * ((H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ u) := by
        calc (H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ (w.symJacobiMat *ᵥ u)
            = ((H.eigenvectorBasis i : Fin (n + 1) → ℝ) ᵥ* w.symJacobiMat) ⬝ᵥ u :=
              Matrix.dotProduct_mulVec _ _ _
          _ = (w.symJacobiMatᵀ *ᵥ (H.eigenvectorBasis i : Fin (n + 1) → ℝ)) ⬝ᵥ u := by
              rw [Matrix.mulVec_transpose]
          _ = (w.symJacobiMat *ᵥ (H.eigenvectorBasis i : Fin (n + 1) → ℝ)) ⬝ᵥ u := by
              rw [w.symJacobiMat_isSymm.eq]
          _ = (H.eigenvalues i • (H.eigenvectorBasis i : Fin (n + 1) → ℝ)) ⬝ᵥ u :=
              congrArg (· ⬝ᵥ u) (H.mulVec_eigenvectorBasis i)
          _ = H.eigenvalues i * ((H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ u) := by
              rw [smul_dotProduct, smul_eq_mul]
      rw [hu, dotProduct_smul, smul_eq_mul] at h1
      have hdot0 : (H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ u = 0 := by
        have hsub : (H.eigenvalues i - (-1)) *
            ((H.eigenvectorBasis i : Fin (n + 1) → ℝ) ⬝ᵥ u) = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hall_ne i))
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct_comm] using hdot0
    apply hu0
    have hrepr0 : H.eigenvectorBasis.repr uE = 0 := by ext i; exact hcoord_zero i
    exact congrArg WithLp.ofLp (H.eigenvectorBasis.repr.map_eq_zero_iff.mp hrepr0)
  obtain ⟨m, hm⟩ := hex
  have hle : w.jacobiEigVal ⟨n, Nat.lt_succ_self n⟩ ≤ w.jacobiEigVal m := by
    by_cases hmeq : m = ⟨n, Nat.lt_succ_self n⟩
    · subst hmeq; exact le_rfl
    · have hlt : m < ⟨n, Nat.lt_succ_self n⟩ := by
        rw [Fin.lt_def]; dsimp; have := m.2; have : m.1 ≠ n := fun h ↦ hmeq (Fin.ext h); omega
      exact (w.jacobiEigVal_strictAnti hlt).le
  have hge : -1 ≤ w.jacobiEigVal ⟨n, Nat.lt_succ_self n⟩ :=
    (abs_le.mp (w.abs_jacobiEigVal_le_one ⟨n, Nat.lt_succ_self n⟩)).1
  linarith

theorem neg_one_lt_jacobiEigVal_of_lt_last {m : Fin (n + 1)} (hm : m.1 < n) :
    -1 < w.jacobiEigVal m := by
  have hlt : m < ⟨n, Nat.lt_succ_self n⟩ := hm
  calc -1 = w.jacobiEigVal ⟨n, Nat.lt_succ_self n⟩ := w.jacobiEigVal_last_eq_neg_one.symm
    _ < w.jacobiEigVal m := w.jacobiEigVal_strictAnti hlt

theorem jacobiEigVal_eq_neg_one_iff {m : Fin (n + 1)} :
    w.jacobiEigVal m = -1 ↔ m = ⟨n, Nat.lt_succ_self n⟩ := by
  constructor
  · intro hm
    by_contra hne
    have hlt : m.1 < n := by have := m.2; have : m.1 ≠ n := fun h ↦ hne (Fin.ext h); omega
    linarith [w.neg_one_lt_jacobiEigVal_of_lt_last hlt]
  · rintro rfl; exact w.jacobiEigVal_last_eq_neg_one

/-- With `v_n(0) > 0`, the minimum-eigenvalue normalized eigenvector `v_n` of `B` equals
`altJacobiVec n` (`x ↦ (-1)^x / √(n + 1)`). -/
theorem jacobiEigVec_last_eq_altJacobiVec :
    w.jacobiEigVec ⟨n, Nat.lt_succ_self n⟩ = altJacobiVec n := by
  have heig : w.jacobiMat *ᵥ altJacobiVec n =
      w.jacobiEigVal ⟨n, Nat.lt_succ_self n⟩ • altJacobiVec n := by
    rw [w.jacobiEigVal_last_eq_neg_one, w.jacobiMat_mulVec_altJacobiVec]
    module
  obtain ⟨c, hc⟩ := w.eq_smul_jacobiEigVec_of_mulVec_eq heig
  have hcsq : c ^ 2 = 1 := by
    have h1 := sum_sq_altJacobiVec n
    rw [hc] at h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at h1
    rw [← Finset.mul_sum, w.sum_sq_jacobiEigVec ⟨n, Nat.lt_succ_self n⟩, mul_one] at h1
    exact h1
  have hc0 : 0 < c := by
    have h0 := congrFun hc 0
    have halt0 : 0 < altJacobiVec n 0 := by
      rw [altJacobiVec, Fin.val_zero, pow_zero]
      positivity
    have hv0 : 0 < w.jacobiEigVec ⟨n, Nat.lt_succ_self n⟩ 0 :=
      w.jacobiEigVec_zero_pos ⟨n, Nat.lt_succ_self n⟩
    rw [h0, Pi.smul_apply, smul_eq_mul] at halt0
    exact pos_of_mul_pos_left halt0 hv0.le
  have hc1 : c = 1 := by nlinarith
  rw [hc, hc1, one_smul]

/-- The alternating mode `a_{n+1}` equals `tensorState (altJacobiVec n) (fun _ ↦ rightEig2)`
(`Theorem 4.4(3)`). -/
theorem modeVecA_last_eq_altEigenVec :
    w.modeVecA ⟨n, Nat.lt_succ_self n⟩ =
      tensorState (altJacobiVec n) (fun _ ↦ rightEig2) := by
  rw [modeVecA, w.jacobiEigVec_last_eq_altJacobiVec]

/-- `b_m = a_m` whenever `λ_m = -1` (line 272 of `main.tex`). -/
theorem modeVecB_eq_modeVecA_of_jacobiEigVal_eq_neg_one {m : Fin (n + 1)}
    (hm : w.jacobiEigVal m = -1) :
    w.modeVecB m = w.modeVecA m := by
  have heig : w.jacobiMat *ᵥ altJacobiVec n = w.jacobiEigVal m • altJacobiVec n := by
    rw [hm, w.jacobiMat_mulVec_altJacobiVec]
    module
  obtain ⟨c, hc⟩ := w.eq_smul_jacobiEigVec_of_mulVec_eq heig
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact altJacobiVec_ne_zero n hc
  have hvc (z : Fin (n + 1)) : c * w.jacobiEigVec m z = altJacobiVec n z := by
    simpa using (congrFun hc z).symm
  have hassoc (a b : ℝ) : c * (a * b) = (c * a) * b := (mul_assoc c a b).symm
  ext ⟨x, j⟩
  apply mul_left_cancel₀ hc_ne
  rw [modeVecB_apply, modeVecA_apply, modeVecA_apply, hassoc, hassoc, hvc, hvc]
  dsimp [altJacobiVec]
  cases j with
  | R =>
    by_cases hxn : x.1 < n
    · rw [shiftStep_R_of_lt x hxn]
      simp only [rightEig2_L, rightEig2_R, pow_succ]
      ring
    · rw [shiftStep_R_of_not_lt x hxn]
  | L =>
    by_cases hx0 : 0 < x.1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx0.ne'
      rw [shiftStep_L_of_pos x hx0]
      simp only [rightEig2_L, rightEig2_R, hk, Nat.succ_sub_one, pow_succ]
      ring
    · rw [shiftStep_L_of_not_pos x hx0]

/-- **Lemma 4.2**: `a_m` and `b_m = S a_m` are linearly dependent if and only
if `λ_m = -1` (equivalently `m = n`), in which case `b_m = a_m`. -/
theorem not_linearIndependent_modeVecA_modeVecB_iff (m : Fin (n + 1)) :
    ¬ LinearIndependent ℝ ![w.modeVecA m, w.modeVecB m] ↔ w.jacobiEigVal m = -1 := by
  constructor
  · intro hdep
    have habs1 : |w.modeVecA m ⬝ᵥ w.modeVecB m| = 1 := by
      refine le_antisymm (w.abs_modeVecA_dot_modeVecB_le_one m) ?_
      by_contra hlt
      push Not at hlt
      apply hdep
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • w.modeVecA m + g 1 • w.modeVecB m = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hdA : (w.modeVecA m) ⬝ᵥ (g 0 • w.modeVecA m + g 1 • w.modeVecB m) = 0 := by
        rw [hg0, dotProduct_zero]
      have hdB : (w.modeVecB m) ⬝ᵥ (g 0 • w.modeVecA m + g 1 • w.modeVecB m) = 0 := by
        rw [hg0, dotProduct_zero]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        w.modeVecA_dot_modeVecA] at hdA
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        w.modeVecB_dot_modeVecB, dotProduct_comm (w.modeVecB m) (w.modeVecA m)] at hdB
      let ip := w.modeVecA m ⬝ᵥ w.modeVecB m
      change g 0 * 1 + g 1 * ip = 0 at hdA
      change g 0 * ip + g 1 * 1 = 0 at hdB
      have hlt1 : -1 < ip := (abs_lt.mp hlt).1
      have hlt2 : ip < 1 := (abs_lt.mp hlt).2
      have hsq_lt : ip ^ 2 < 1 := by nlinarith
      have hg1_mul : g 1 * (1 - ip ^ 2) = 0 := by linear_combination hdB - ip * hdA
      have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right (by linarith)
      have hg0' : g 0 = 0 := by linear_combination hdA - ip * hg1
      intro i; fin_cases i <;> assumption
    let v := w.jacobiEigVec m
    have hsum_sq : ∑ x : Fin (n + 1), (v x) ^ 2 = 1 := w.sum_sq_jacobiEigVec m
    have hsum0 : ∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2 =
        1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 := by
      have h := Fin.sum_univ_castSucc (fun x : Fin (n + 1) ↦ (v x) ^ 2)
      rw [hsum_sq] at h
      exact by linarith [show ∑ k : Fin n, (v k.castSucc) ^ 2 =
        ∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2 from rfl,
        show (v (Fin.last n)) ^ 2 = (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 from rfl]
    have hsum1 : ∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2 = 1 - (v 0) ^ 2 := by
      have h := Fin.sum_univ_succ (fun x : Fin (n + 1) ↦ (v x) ^ 2)
      rw [hsum_sq] at h
      exact by linarith [show ∑ k : Fin n, (v k.succ) ^ 2 =
        ∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2 from rfl]
    let Sabs := ∑ k : Fin n, |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩|
    let endAvg := ((v 0) ^ 2 + (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) / 2
    have hcs_sq : Sabs ^ 2 ≤ (1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) * (1 - (v 0) ^ 2) := by
      rw [← hsum0, ← hsum1]
      simpa [Sabs, sq_abs] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun k ↦ |v ⟨k.1, by omega⟩|) (fun k ↦ |v ⟨k.1 + 1, by omega⟩|))
    have hend_nonneg : 0 ≤ endAvg := by dsimp [endAvg]; positivity
    have htri1 : |w.modeVecA m ⬝ᵥ w.modeVecB m| ≤
        |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| + endAvg := by
      rw [w.modeVecA_dot_modeVecB]
      calc |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) + endAvg|
          ≤ |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| + |endAvg| :=
            abs_add_le _ _
        _ = |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| + endAvg := by
            rw [abs_of_nonneg hend_nonneg]
    have htri2 : |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)| ≤ Sabs := by
      rw [abs_neg]
      simpa only [Sabs, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun k : Fin n ↦ v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩)
          Finset.univ)
    have hSabs_ge : 1 - endAvg ≤ Sabs := by linarith
    have h0le : (v 0) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun x : Fin (n + 1) ↦ (v x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))
      linarith
    have hnle : (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun x : Fin (n + 1) ↦ (v x) ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)
      linarith
    have hbd_eq : (v 0) ^ 2 = (v ⟨n, Nat.lt_succ_self n⟩) ^ 2 := by
      have hmid : 0 ≤ ((1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) + (1 - (v 0) ^ 2)) / 2 := by
        linarith
      have hmid_le : ((1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) + (1 - (v 0) ^ 2)) / 2 ≤ Sabs := by
        dsimp [endAvg] at hSabs_ge; linarith
      have hsq_mid : (((1 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2) + (1 - (v 0) ^ 2)) / 2) ^ 2 ≤
          Sabs ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hmid, abs_of_nonneg (by linarith)]; exact hmid_le)
      nlinarith [sq_nonneg ((v 0) ^ 2 - (v ⟨n, Nat.lt_succ_self n⟩) ^ 2)]
    have hSabs_eq : Sabs = 1 - (v 0) ^ 2 := by
      have hle : Sabs ≤ 1 - (v 0) ^ 2 := by
        have h1 : Sabs ^ 2 ≤ (1 - (v 0) ^ 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - (v 0) ^ 2)]
      dsimp [endAvg] at hSabs_ge
      linarith
    have hdiff_sq_zero : ∑ k : Fin n, (|v ⟨k.1, by omega⟩| - |v ⟨k.1 + 1, by omega⟩|) ^ 2 = 0 := by
      have hexp : ∑ k : Fin n, (|v ⟨k.1, by omega⟩| - |v ⟨k.1 + 1, by omega⟩|) ^ 2 =
          (∑ k : Fin n, (v ⟨k.1, by omega⟩) ^ 2) - 2 * Sabs +
            (∑ k : Fin n, (v ⟨k.1 + 1, by omega⟩) ^ 2) := by
        have hterm : ∀ k : Fin n,
            (|v ⟨k.1, by omega⟩| - |v ⟨k.1 + 1, by omega⟩|) ^ 2 =
              (v ⟨k.1, by omega⟩) ^ 2 - 2 * (|v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩|) +
                (v ⟨k.1 + 1, by omega⟩) ^ 2 := by
          intro k; rw [sub_sq, sq_abs, sq_abs]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hexp, hsum0, hsum1, ← hbd_eq, hSabs_eq]
      ring
    have habs_eq_all : ∀ k : Fin n, |v ⟨k.1, by omega⟩| = |v ⟨k.1 + 1, by omega⟩| := by
      intro k
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hdiff_sq_zero k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    have habs_const : ∀ x : Fin (n + 1), |v x| = |v 0| := by
      intro ⟨x, hx⟩
      induction x with
      | zero => rfl
      | succ k ih =>
        exact (habs_eq_all ⟨k, by omega⟩).symm.trans (ih (by omega))
    have hv0_ne : v 0 ≠ 0 := by
      intro h0
      apply w.jacobiEigVec_ne_zero m
      ext x
      have := habs_const x
      rw [h0, abs_zero, abs_eq_zero] at this
      exact this
    have hneg_prod : -(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) = Sabs := by
      by_contra hne
      have hpos_end : 0 < endAvg := by
        dsimp [endAvg]; rw [← hbd_eq]; positivity
      have hX_bounds := abs_le.mp htri2
      have hlt_S : -(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) < Sabs :=
        lt_of_le_of_ne hX_bounds.2 hne
      have habs_lt : |-(∑ k : Fin n, v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) + endAvg| < 1 := by
        rw [abs_lt]
        dsimp [endAvg] at hSabs_ge hpos_end ⊢
        constructor <;> linarith
      rw [w.modeVecA_dot_modeVecB] at habs1
      linarith
    have hterm_neg : ∀ k : Fin n,
        -(v ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩) =
          |v ⟨k.1, by omega⟩| * |v ⟨k.1 + 1, by omega⟩| := by
      intro k
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          -(v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩) ≤
            |v ⟨i.1, by omega⟩| * |v ⟨i.1 + 1, by omega⟩| := by
        intro i _; rw [← abs_mul]; exact neg_le_abs _
      have hsum_eq : ∑ i : Fin n, -(v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩) =
          ∑ i : Fin n, |v ⟨i.1, by omega⟩| * |v ⟨i.1 + 1, by omega⟩| := by
        rw [Finset.sum_neg_distrib]; exact hneg_prod
      exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq k (Finset.mem_univ k)
    have halt_step : ∀ k : Fin n, v ⟨k.1 + 1, by omega⟩ = -v ⟨k.1, by omega⟩ := by
      intro k
      have ht := hterm_neg k
      have ha1 : |v ⟨k.1, by omega⟩| = |v 0| := habs_const _
      have ha2 : |v ⟨k.1 + 1, by omega⟩| = |v 0| := habs_const _
      rw [ha1, ha2] at ht
      have hsq_k : (v ⟨k.1, by omega⟩) ^ 2 = |v 0| * |v 0| := by
        rw [← sq_abs, ha1, sq]
      have hmul : v ⟨k.1, by omega⟩ * (v ⟨k.1 + 1, by omega⟩ + v ⟨k.1, by omega⟩) = 0 := by
        linarith
      have hne0 : v ⟨k.1, by omega⟩ ≠ 0 := by
        intro h0; rw [h0, abs_zero] at ha1; exact hv0_ne (abs_eq_zero.mp ha1.symm)
      exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_left hne0)
    have halt_all : ∀ x : Fin (n + 1), v x = (-1 : ℝ) ^ x.1 * v 0 := by
      intro ⟨x, hx⟩
      induction x with
      | zero => simp
      | succ k ih => rw [halt_step ⟨k, by omega⟩, ih (by omega), pow_succ]; ring
    have hv_smul : v = (v 0 * Real.sqrt (n + 1)) • altJacobiVec n := by
      have hn1 : Real.sqrt (n + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, altJacobiVec, halt_all x]
      field_simp [hn1]
    have heig1 := w.jacobiMat_mulVec_jacobiEigVec m
    have heig2 : w.jacobiMat *ᵥ v = (-1 : ℝ) • v := by
      rw [hv_smul, Matrix.mulVec_smul, w.jacobiMat_mulVec_altJacobiVec]
      module
    have hdiff : (w.jacobiEigVal m - (-1)) • v = 0 := by
      rw [sub_smul, ← heig1, ← heig2, sub_self]
    rcases smul_eq_zero.mp hdiff with hlam | hv0
    · exact sub_eq_zero.mp hlam
    · exact absurd hv0 (w.jacobiEigVec_ne_zero m)
  · intro hm hlin
    have hB_eq_A := w.modeVecB_eq_modeVecA_of_jacobiEigVal_eq_neg_one hm
    have h0 := Fintype.linearIndependent_iff.mp hlin (![1, -1]) (by
      simp [Fin.sum_univ_two, hB_eq_A]) 0
    simp at h0

end CRWPath

end

end Papers.arxiv_2310_20220
