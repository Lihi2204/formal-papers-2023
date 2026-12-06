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

public import Papers.arxiv_2310_20220.RootRegimes
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Stationary Birth-Death Distribution, Main Spectral Theorem, and Limiting Distribution

This module formalizes Section 4.2 and Section 4.3 (`Main results`,
`Theorem 4.4` and `Corollary 4.5`) of Ide and Narimatsu (`arXiv:2310.20220v1`):
- the birth-death stationary distribution `v_0` (`CRWPath.statPosDist`) and birth-death
  transition matrix `Q` (`CRWPath.birthDeathMat`) satisfying detailed balance (`Eq. (12)`),
- the stationary eigenvector `u_0 = ∑_x v_0(x) |x⟩ ⊗ |w_{1,x}⟩` of `U` for eigenvalue `μ_0 = 1`
  (`CRWPath.statEigVec`) and its total-probability normalization (`Eq. (13)`), contrasted with
  the zero-sum property (`Eq. (11)`) of all Jacobi-induced eigenvectors,
- `Theorem 4.4`: simplicity of the entire `2(n + 1)`-point spectrum of `U`,
  complete eigenbasis (`CRWPath.eigenBasis`), and spectral expansion of `U` and `U^t`,
- `Corollary 4.5`: convergence of `U^t φ` to `u_0` and of the position
  distribution `ℙ_{|φ⟩}(X_t = x)` to `p_{∞,n}(x) = v_0(x)` (`Eqs. (14)–(15)`) for any initial
  probability distribution `φ`.

## Main declarations

- `Papers.arxiv_2310_20220.CRWPath.statPosDist`, `CRWPath.birthDeathMat`: Stationary
  distribution `v_0` and birth-death transition matrix `Q` (Section 4.2, `Eq. (12)`).
- `Papers.arxiv_2310_20220.CRWPath.statEigVec`: Stationary eigenvector `u_0` of `U` for
  eigenvalue `1`.
- `Papers.arxiv_2310_20220.CRWPath.EigenIdx`, `CRWPath.eigenVal`, `CRWPath.eigenVec`,
  `CRWPath.eigenBasis`: The `2(n + 1)` simple eigenvalues and basis of eigenvectors of `U`.
- `Papers.arxiv_2310_20220.CRWPath.main_spectral_theorem`: Complete spectral theorem
  (`Theorem 4.4`).
- `Papers.arxiv_2310_20220.CRWPath.limitingDist`, `CRWPath.tendsto_posProb_evolOp_pow`:
  Limiting position distribution `p_{∞,n}` (`Corollary 4.5`).

## Source correspondence

Corresponds to `main.tex` (Section 4.2 and Section 4.3, lines 446–559):
- `Eqs. (11)–(13)` (lines 450–494): `CRWPath.statPosDist`,
  `CRWPath.birthDeathMat`, `statPosDist_detailed_balance`, `birthDeathMat_mulVec_statPosDist`,
  `CRWPath.statEigVec`, `evolOp_mulVec_statEigVec`, `sum_statEigVec_eq_one`.
- `Theorem 4.4` (lines 501–533): `CRWPath.eigenBasis`, `CRWPath.main_spectral_theorem`,
  `CRWPath.evolOp_mulVec_eq_sum_eigenBasis`, `CRWPath.evolOp_pow_mulVec_eq_sum_eigenBasis`.
- `Corollary 4.5` and `Eqs. (14)–(16)` (lines 535–556):
  `CRWPath.limitingDist`, `CRWPath.tendsto_evolOp_pow_mulVec`,
  `CRWPath.tendsto_posProb_evolOp_pow`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for path non-triviality (`1 ≤ n`) and
the strict boundary bounds `p_{x,L} < 1` and `p_{x,R} > 0` required for positivity of `v_0` and
irreducibility of `U`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2310_20220

noncomputable section

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-! ### 1. Stationary Birth-Death Distribution `v_0` and Transition Matrix `Q` -/

/-- Unnormalized birth-death stationary ratio `∏_{y=0}^{x-1} (1 - p_{y,L}) / ∏_{y=1}^x p_{y,R}`
(line 468 of `main.tex`). -/
def statPosRatio (x : Fin (n + 1)) : ℝ :=
  (∏ k : Fin x.1, (1 - w.pL ⟨k.1, by omega⟩)) /
    (∏ k : Fin x.1, w.pR ⟨k.1 + 1, by omega⟩)

/-- Definitional expansion of `CRWPath.statPosRatio`. -/
theorem statPosRatio_def (x : Fin (n + 1)) :
    w.statPosRatio x =
      (∏ k : Fin x.1, (1 - w.pL ⟨k.1, by omega⟩)) /
        (∏ k : Fin x.1, w.pR ⟨k.1 + 1, by omega⟩) := by rfl

@[simp]
theorem statPosRatio_zero : w.statPosRatio 0 = 1 := by
  dsimp [statPosRatio]
  rw [Finset.prod_eq_one (fun k _ ↦ Fin.elim0 k), Finset.prod_eq_one (fun k _ ↦ Fin.elim0 k),
    div_one]

theorem statPosRatio_pos (x : Fin (n + 1)) : 0 < w.statPosRatio x := by
  dsimp [statPosRatio]
  refine div_pos (Finset.prod_pos fun k _ ↦ sub_pos.mpr (w.pL_lt_one _))
    (Finset.prod_pos fun k _ ↦ w.pR_pos _)

theorem statPosRatio_succ {k : ℕ} (hk : k < n) :
    w.statPosRatio ⟨k + 1, by omega⟩ =
      ((1 - w.pL ⟨k, by omega⟩) / w.pR ⟨k + 1, by omega⟩) * w.statPosRatio ⟨k, by omega⟩ := by
  dsimp [statPosRatio]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  dsimp
  ring

/-- Normalization constant `v_0(0) = (∑_{x=0}^n statPosRatio(x))⁻¹` (line 472 of `main.tex`). -/
def statPosZero : ℝ :=
  (∑ x : Fin (n + 1), w.statPosRatio x)⁻¹

/-- Definitional expansion of `CRWPath.statPosZero`. -/
theorem statPosZero_def : w.statPosZero = (∑ x : Fin (n + 1), w.statPosRatio x)⁻¹ := by rfl

theorem statPosZero_pos : 0 < w.statPosZero := by
  dsimp [statPosZero]
  rw [inv_pos]
  exact Finset.sum_pos (fun x _ ↦ w.statPosRatio_pos x) Finset.univ_nonempty

/-- Stationary distribution `v_0(x)` of the associated birth-death chain on `{0, ..., n}`
(lines 468–473 of `main.tex`). -/
def statPosDist (x : Fin (n + 1)) : ℝ :=
  w.statPosRatio x * w.statPosZero

/-- Definitional expansion of `CRWPath.statPosDist`. -/
theorem statPosDist_def (x : Fin (n + 1)) :
    w.statPosDist x = w.statPosRatio x * w.statPosZero := by rfl

theorem statPosDist_pos (x : Fin (n + 1)) : 0 < w.statPosDist x :=
  mul_pos (w.statPosRatio_pos x) w.statPosZero_pos

theorem sum_statPosDist_eq_one : ∑ x : Fin (n + 1), w.statPosDist x = 1 := by
  simp_rw [statPosDist]
  rw [← Finset.sum_mul, statPosZero, mul_inv_cancel₀]
  exact (Finset.sum_pos (fun x _ ↦ w.statPosRatio_pos x) Finset.univ_nonempty).ne'

/-- **Equation (12)**: Detailed balance
`v_0(x)(1 - p_{x,L}) = v_0(x+1) p_{x+1,R}` for `x = 0, ..., n - 1`. -/
theorem statPosDist_detailed_balance {k : ℕ} (hk : k < n) :
    w.statPosDist ⟨k, by omega⟩ * (1 - w.pL ⟨k, by omega⟩) =
      w.statPosDist ⟨k + 1, by omega⟩ * w.pR ⟨k + 1, by omega⟩ := by
  have hpR : w.pR ⟨k + 1, by omega⟩ ≠ 0 := (w.pR_pos _).ne'
  dsimp [statPosDist]
  rw [w.statPosRatio_succ hk]
  calc w.statPosRatio ⟨k, by omega⟩ * w.statPosZero * (1 - w.pL ⟨k, by omega⟩)
      = (1 - w.pL ⟨k, by omega⟩) * w.statPosRatio ⟨k, by omega⟩ * w.statPosZero *
          (w.pR ⟨k + 1, by omega⟩ / w.pR ⟨k + 1, by omega⟩) := by
        rw [div_self hpR, mul_one]; ring
    _ = (1 - w.pL ⟨k, by omega⟩) / w.pR ⟨k + 1, by omega⟩ *
          w.statPosRatio ⟨k, by omega⟩ * w.statPosZero * w.pR ⟨k + 1, by omega⟩ := by ring

/-- Associated birth-death probability transition matrix `Q` on `{0, ..., n}`
(lines 481–489 of `main.tex`). -/
def birthDeathMat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then w.pR 0 / (1 - w.nu2Const)
    else if i.1 + 1 = j.1 then w.pR j / (1 - w.nu2Const)
    else if j.1 + 1 = i.1 then (1 - w.pL j) / (1 - w.nu2Const)
    else if i.1 = n ∧ j.1 = n then (1 - w.pL ⟨n, Nat.lt_succ_self n⟩) / (1 - w.nu2Const)
    else 0

/-- Definitional expansion of `CRWPath.birthDeathMat`. -/
theorem birthDeathMat_def :
    w.birthDeathMat = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then w.pR 0 / (1 - w.nu2Const)
      else if i.1 + 1 = j.1 then w.pR j / (1 - w.nu2Const)
      else if j.1 + 1 = i.1 then (1 - w.pL j) / (1 - w.nu2Const)
      else if i.1 = n ∧ j.1 = n then (1 - w.pL ⟨n, Nat.lt_succ_self n⟩) / (1 - w.nu2Const)
      else 0 := by rfl

theorem birthDeathMat_nonneg (i j : Fin (n + 1)) : 0 ≤ w.birthDeathMat i j := by
  have h1nu : 0 < 1 - w.nu2Const := w.one_sub_nu2Const_pos
  dsimp [birthDeathMat]
  split_ifs
  · exact div_nonneg (w.pR_pos 0).le h1nu.le
  · exact div_nonneg (w.pR_pos j).le h1nu.le
  · exact div_nonneg (sub_nonneg.mpr (w.pL_lt_one j).le) h1nu.le
  · exact div_nonneg (sub_nonneg.mpr (w.pL_lt_one _).le) h1nu.le
  · exact le_rfl

theorem birthDeathMat_apply_zero_zero :
    w.birthDeathMat 0 0 = w.pR 0 / (1 - w.nu2Const) := by
  dsimp [birthDeathMat]

theorem birthDeathMat_apply_last_last :
    w.birthDeathMat ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ =
      (1 - w.pL ⟨n, Nat.lt_succ_self n⟩) / (1 - w.nu2Const) := by
  have hn_pos : 0 < n := w.hn
  dsimp [birthDeathMat]
  split_ifs <;> first | rfl | omega

theorem birthDeathMat_apply_sub_one {i j : Fin (n + 1)} (h : i.1 + 1 = j.1) :
    w.birthDeathMat i j = w.pR j / (1 - w.nu2Const) := by
  dsimp [birthDeathMat]
  split_ifs <;> first | rfl | omega

theorem birthDeathMat_apply_add_one {i j : Fin (n + 1)} (h : j.1 + 1 = i.1) :
    w.birthDeathMat i j = (1 - w.pL j) / (1 - w.nu2Const) := by
  dsimp [birthDeathMat]
  split_ifs <;> first | rfl | omega

theorem birthDeathMat_apply_eq_zero {i j : Fin (n + 1)}
    (h0 : ¬ (i.1 = 0 ∧ j.1 = 0)) (hsub : i.1 + 1 ≠ j.1) (hadd : j.1 + 1 ≠ i.1)
    (hn : ¬ (i.1 = n ∧ j.1 = n)) :
    w.birthDeathMat i j = 0 := by
  dsimp [birthDeathMat]
  split_ifs; rfl

private lemma col_sum_eq_one_sub_nu2Const {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (j : Fin (n + 1)) :
    w.pR j + (1 - w.pL j) = 1 - w.nu2Const := by
  have h1 : w.nu2 j = w.nu2Const := nu2_eq_nu2Const hiso j
  rw [nu2_def] at h1
  linarith

/-- Each column of `Q` sums to `1` under `Assumption 4.1`. -/
theorem sum_birthDeathMat_col {w : CRWPath n} (hiso : w.IsIsospectralCoin) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), w.birthDeathMat i j = 1 := by
  have hn_pos : 0 < n := w.hn
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  have hcol_id : w.pR j + (1 - w.pL j) = 1 - w.nu2Const :=
    col_sum_eq_one_sub_nu2Const hiso j
  by_cases hj0 : j.1 = 0
  · have hjeq : j = 0 := Fin.ext hj0
    subst hjeq
    let i0 : Fin (n + 1) := 0
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, w.birthDeathMat i 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi_ne0 : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hi_ne1 : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      exact w.birthDeathMat_apply_eq_zero (by simp [hi_ne0]) (by omega)
        (by simp [hi_ne1.symm]) (by simp; omega)
    have h00 : w.birthDeathMat i0 0 = w.pR 0 / (1 - w.nu2Const) := w.birthDeathMat_apply_zero_zero
    have h10 : w.birthDeathMat i1 0 = (1 - w.pL 0) / (1 - w.nu2Const) :=
      w.birthDeathMat_apply_add_one (by dsimp [i1])
    rw [hrest, add_zero, h00, h10, ← add_div, hcol_id, div_self h1nu]
  · by_cases hjn : j.1 = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      subst hjeq
      let in1 : Fin (n + 1) := ⟨n - 1, by omega⟩
      let inn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hin1n : in1 ≠ inn := fun h ↦ by
        have := congrArg Fin.val h; dsimp [in1, inn] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ in1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hin1n.symm, Finset.mem_univ inn⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase in1).erase inn, w.birthDeathMat i inn = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnen : i ≠ inn := (Finset.mem_erase.mp hi).1
        have hnen1 : i ≠ in1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi_nen : i.1 ≠ n := fun h ↦ hnen (Fin.ext h)
        have hi_nen1 : i.1 ≠ n - 1 := fun h ↦ hnen1 (Fin.ext h)
        exact w.birthDeathMat_apply_eq_zero (by dsimp [inn]; omega)
          (by dsimp [inn]; omega) (by dsimp [inn]; have := i.2; omega) (by simp [hi_nen])
      have hup : w.birthDeathMat in1 inn = w.pR inn / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_sub_one (by dsimp [in1, inn]; omega)
      have hdiag : w.birthDeathMat inn inn = (1 - w.pL inn) / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_last_last
      rw [hrest, add_zero, hup, hdiag, ← add_div, hcol_id, div_self h1nu]
    · have hj_gt0 : 0 < j.1 := by omega
      have hj_ltn : j.1 < n := by have := j.2; omega
      let im : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
      let ip : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      have himp : im ≠ ip := fun h ↦ by have := congrArg Fin.val h; dsimp [im, ip] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨himp.symm, Finset.mem_univ ip⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase im).erase ip, w.birthDeathMat i j = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnep : i ≠ ip := (Finset.mem_erase.mp hi).1
        have hnem : i ≠ im := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi_nem : i.1 ≠ j.1 - 1 := fun h ↦ hnem (Fin.ext h)
        have hi_nep : i.1 ≠ j.1 + 1 := fun h ↦ hnep (Fin.ext h)
        exact w.birthDeathMat_apply_eq_zero (by omega) (by omega) (by omega) (by omega)
      have hup : w.birthDeathMat im j = w.pR j / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_sub_one (by dsimp [im]; omega)
      have hdn : w.birthDeathMat ip j = (1 - w.pL j) / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_add_one (by dsimp [ip])
      rw [hrest, add_zero, hup, hdn, ← add_div, hcol_id, div_self h1nu]

/-- `v_0` is the stationary distribution of the birth-death chain `Q` (`Q v_0 = v_0`, line 492
of `main.tex`). -/
theorem birthDeathMat_mulVec_statPosDist {w : CRWPath n} (hiso : w.IsIsospectralCoin) :
    w.birthDeathMat *ᵥ w.statPosDist = w.statPosDist := by
  have hn_pos : 0 < n := w.hn
  have h1nu : 1 - w.nu2Const ≠ 0 := w.one_sub_nu2Const_ne_zero
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi0 : i.1 = 0
  · have hieq : i = 0 := Fin.ext hi0
    subst hieq
    let j0 : Fin (n + 1) := 0
    let j1 : Fin (n + 1) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
        w.birthDeathMat 0 j * w.statPosDist j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hne0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj_ne0 : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hj_ne1 : j.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      rw [w.birthDeathMat_apply_eq_zero (by simp [hj_ne0]) (by simp [hj_ne1.symm])
        (by simp) (by simp; omega), zero_mul]
    have h00 : w.birthDeathMat 0 j0 = w.pR 0 / (1 - w.nu2Const) := w.birthDeathMat_apply_zero_zero
    have h01 : w.birthDeathMat 0 j1 = w.pR j1 / (1 - w.nu2Const) :=
      w.birthDeathMat_apply_sub_one (by dsimp [j1])
    have hbal := w.statPosDist_detailed_balance (k := 0) hn_pos
    have hcol : w.pR 0 + (1 - w.pL 0) = 1 - w.nu2Const :=
      col_sum_eq_one_sub_nu2Const hiso 0
    rw [hrest, add_zero, h00, h01]
    dsimp [j0, j1] at hbal ⊢
    calc (w.pR 0 / (1 - w.nu2Const)) * w.statPosDist 0 +
          (w.pR ⟨1, by omega⟩ / (1 - w.nu2Const)) * w.statPosDist ⟨1, by omega⟩
        = (w.statPosDist 0 * w.pR 0 +
            w.statPosDist ⟨1, by omega⟩ * w.pR ⟨1, by omega⟩) / (1 - w.nu2Const) := by ring
      _ = (w.statPosDist 0 * w.pR 0 +
            w.statPosDist 0 * (1 - w.pL 0)) / (1 - w.nu2Const) := by rw [← hbal]
      _ = w.statPosDist 0 * ((w.pR 0 + (1 - w.pL 0)) / (1 - w.nu2Const)) := by ring
      _ = w.statPosDist 0 := by rw [hcol, div_self h1nu, mul_one]
  · by_cases hin : i.1 = n
    · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
      subst hieq
      let jn1 : Fin (n + 1) := ⟨n - 1, by omega⟩
      let jnn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hjn1n : jn1 ≠ jnn := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jn1, jnn] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jn1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjn1n.symm, Finset.mem_univ jnn⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase jn1).erase jnn,
          w.birthDeathMat jnn j * w.statPosDist j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnen : j ≠ jnn := (Finset.mem_erase.mp hj).1
        have hnen1 : j ≠ jn1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj_nen : j.1 ≠ n := fun h ↦ hnen (Fin.ext h)
        have hj_nen1 : j.1 ≠ n - 1 := fun h ↦ hnen1 (Fin.ext h)
        rw [w.birthDeathMat_apply_eq_zero (by dsimp [jnn]; omega)
          (by dsimp [jnn]; have := j.2; omega) (by dsimp [jnn]; omega) (by simp [hj_nen]),
          zero_mul]
      have hdn : w.birthDeathMat jnn jn1 = (1 - w.pL jn1) / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_add_one (by dsimp [jnn, jn1]; omega)
      have hdiag : w.birthDeathMat jnn jnn = (1 - w.pL jnn) / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_last_last
      have hbal := w.statPosDist_detailed_balance (k := n - 1) (by omega)
      have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = jnn := by ext; dsimp [jnn]; omega
      rw [hidx] at hbal
      have hcol : w.pR jnn + (1 - w.pL jnn) = 1 - w.nu2Const :=
        col_sum_eq_one_sub_nu2Const hiso jnn
      rw [hrest, add_zero, hdn, hdiag]
      calc ((1 - w.pL jn1) / (1 - w.nu2Const)) * w.statPosDist jn1 +
            ((1 - w.pL jnn) / (1 - w.nu2Const)) * w.statPosDist jnn
          = (w.statPosDist jn1 * (1 - w.pL jn1) +
              w.statPosDist jnn * (1 - w.pL jnn)) / (1 - w.nu2Const) := by ring
        _ = (w.statPosDist jnn * w.pR jnn +
              w.statPosDist jnn * (1 - w.pL jnn)) / (1 - w.nu2Const) := by rw [hbal]
        _ = w.statPosDist jnn * ((w.pR jnn + (1 - w.pL jnn)) / (1 - w.nu2Const)) := by ring
        _ = w.statPosDist jnn := by rw [hcol, div_self h1nu, mul_one]
    · have hi_gt0 : 0 < i.1 := by omega
      have hi_ltn : i.1 < n := by have := i.2; omega
      let jm : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
      let jp : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      have hjmp : jm ≠ jp := fun h ↦ by have := congrArg Fin.val h; dsimp [jm, jp] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjmp.symm, Finset.mem_univ jp⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase jm).erase jp,
          w.birthDeathMat i j * w.statPosDist j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnep : j ≠ jp := (Finset.mem_erase.mp hj).1
        have hnem : j ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj_nem : j.1 ≠ i.1 - 1 := fun h ↦ hnem (Fin.ext h)
        have hj_nep : j.1 ≠ i.1 + 1 := fun h ↦ hnep (Fin.ext h)
        rw [w.birthDeathMat_apply_eq_zero (by omega) (by omega) (by omega) (by omega), zero_mul]
      have hdn : w.birthDeathMat i jm = (1 - w.pL jm) / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_add_one (by dsimp [jm]; omega)
      have hup : w.birthDeathMat i jp = w.pR jp / (1 - w.nu2Const) :=
        w.birthDeathMat_apply_sub_one (by dsimp [jp])
      have hbal1 := w.statPosDist_detailed_balance (k := i.1 - 1) (by omega)
      have hidx1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp; omega
      rw [hidx1] at hbal1
      have hbal2 := w.statPosDist_detailed_balance (k := i.1) hi_ltn
      have hcol : w.pR i + (1 - w.pL i) = 1 - w.nu2Const :=
        col_sum_eq_one_sub_nu2Const hiso i
      rw [hrest, add_zero, hdn, hup]
      dsimp [jm, jp] at hbal1 hbal2 ⊢
      calc ((1 - w.pL ⟨i.1 - 1, by omega⟩) / (1 - w.nu2Const)) *
              w.statPosDist ⟨i.1 - 1, by omega⟩ +
            (w.pR ⟨i.1 + 1, by omega⟩ / (1 - w.nu2Const)) * w.statPosDist ⟨i.1 + 1, by omega⟩
          = (w.statPosDist ⟨i.1 - 1, by omega⟩ * (1 - w.pL ⟨i.1 - 1, by omega⟩) +
              w.statPosDist ⟨i.1 + 1, by omega⟩ * w.pR ⟨i.1 + 1, by omega⟩) /
              (1 - w.nu2Const) := by ring
        _ = (w.statPosDist i * w.pR i + w.statPosDist i * (1 - w.pL i)) /
              (1 - w.nu2Const) := by rw [hbal1, ← hbal2]
        _ = w.statPosDist i * ((w.pR i + (1 - w.pL i)) / (1 - w.nu2Const)) := by ring
        _ = w.statPosDist i := by rw [hcol, div_self h1nu, mul_one]

/-! ### 2. Stationary Eigenvector `u_0` and Zero-Sum Property of Jacobi Modes -/

/-- Stationary eigenvector `u_0 = ∑_{x=0}^n v_0(x) |x⟩ ⊗ |w_{1,x}⟩` of `U` for eigenvalue `1`
(lines 452–455 of `main.tex`). -/
def statEigVec : StateSpace n :=
  tensorState w.statPosDist w.rightEig1

@[simp]
theorem statEigVec_apply (x : Fin (n + 1)) (j : CoinDir) :
    w.statEigVec (x, j) = w.statPosDist x * w.rightEig1 x j := by
  rw [statEigVec, tensorState_apply]

/-- `C u_0 = u_0` (line 461 of `main.tex`). -/
theorem coinOp_mulVec_statEigVec :
    w.coinOp *ᵥ w.statEigVec = w.statEigVec := by
  ext ⟨x, j⟩
  rw [w.coinOp_mulVec]
  simp only [statEigVec_apply]
  have hrow := congrFun (w.coinMat_mulVec_rightEig1 x) j
  rw [Matrix.mulVec, dotProduct] at hrow
  calc ∑ k : CoinDir, w.coinMat x j k * (w.statPosDist x * w.rightEig1 x k)
      = w.statPosDist x * ∑ k : CoinDir, w.coinMat x j k * w.rightEig1 x k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = w.statPosDist x * w.rightEig1 x j := by rw [hrow]

/-- `S u_0 = u_0` under `Assumption 4.1` via detailed balance (`Eq. (12)`). -/
theorem shiftOp_mulVec_statEigVec {w : CRWPath n} (hiso : w.IsIsospectralCoin) :
    shiftOp n *ᵥ w.statEigVec = w.statEigVec := by
  ext ⟨x, j⟩
  rw [shiftOp_mulVec]
  cases j with
  | R =>
    by_cases hxn : x.1 < n
    · rw [shiftStep_R_of_lt x hxn]
      simp only [statEigVec_apply, rightEig1_L, rightEig1_R]
      have hbal := w.statPosDist_detailed_balance (k := x.1) hxn
      have hnu1 : w.nu2 ⟨x.1 + 1, by omega⟩ = w.nu2Const := nu2_eq_nu2Const hiso _
      have hnu2 : w.nu2 x = w.nu2Const := nu2_eq_nu2Const hiso x
      rw [hnu1, hnu2]
      calc w.statPosDist ⟨x.1 + 1, by omega⟩ * (w.pR ⟨x.1 + 1, by omega⟩ / (1 - w.nu2Const))
          = (w.statPosDist ⟨x.1 + 1, by omega⟩ * w.pR ⟨x.1 + 1, by omega⟩) /
              (1 - w.nu2Const) := by ring
        _ = (w.statPosDist x * (1 - w.pL x)) / (1 - w.nu2Const) := by rw [← hbal]
        _ = w.statPosDist x * ((1 - w.pL x) / (1 - w.nu2Const)) := by ring
    · rw [shiftStep_R_of_not_lt x hxn]
  | L =>
    by_cases hx0 : 0 < x.1
    · rw [shiftStep_L_of_pos x hx0]
      simp only [statEigVec_apply, rightEig1_L, rightEig1_R]
      have hbal := w.statPosDist_detailed_balance (k := x.1 - 1) (by have := x.2; omega)
      have hidx : (⟨x.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = x := by ext; dsimp; omega
      rw [hidx] at hbal
      have hnu1 : w.nu2 ⟨x.1 - 1, by omega⟩ = w.nu2Const := nu2_eq_nu2Const hiso _
      have hnu2 : w.nu2 x = w.nu2Const := nu2_eq_nu2Const hiso x
      rw [hnu1, hnu2]
      calc w.statPosDist ⟨x.1 - 1, by omega⟩ *
              ((1 - w.pL ⟨x.1 - 1, by omega⟩) / (1 - w.nu2Const))
          = (w.statPosDist ⟨x.1 - 1, by omega⟩ * (1 - w.pL ⟨x.1 - 1, by omega⟩)) /
              (1 - w.nu2Const) := by ring
        _ = (w.statPosDist x * w.pR x) / (1 - w.nu2Const) := by rw [hbal]
        _ = w.statPosDist x * (w.pR x / (1 - w.nu2Const)) := by ring
    · rw [shiftStep_L_of_not_pos x hx0]

/-- `U u_0 = u_0` (`μ_0 = 1`, line 461 of `main.tex`). -/
theorem evolOp_mulVec_statEigVec {w : CRWPath n} (hiso : w.IsIsospectralCoin) :
    w.evolOp *ᵥ w.statEigVec = w.statEigVec := by
  rw [w.evolOp_mulVec, w.coinOp_mulVec_statEigVec, shiftOp_mulVec_statEigVec hiso]

theorem posProb_statEigVec (x : Fin (n + 1)) :
    posProb w.statEigVec x = w.statPosDist x := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  rw [posProb_def, statEigVec_apply, statEigVec_apply, rightEig1_L, rightEig1_R]
  rw [nu2_def] at h1 ⊢
  calc w.statPosDist x * (w.pR x / (1 - (w.pL x - w.pR x))) +
        w.statPosDist x * ((1 - w.pL x) / (1 - (w.pL x - w.pR x)))
      = w.statPosDist x * ((1 - (w.pL x - w.pR x)) / (1 - (w.pL x - w.pR x))) := by ring
    _ = w.statPosDist x := by rw [div_self h1, mul_one]

/-- **Equation (13)**: `∑_{x, J} u_0(x, J) = ∑_x v_0(x) = 1`. -/
theorem sum_statEigVec_eq_one :
    ∑ s : Fin (n + 1) × CoinDir, w.statEigVec s = 1 := by
  rw [← sum_posProb_eq_sum]
  simp_rw [w.posProb_statEigVec]
  exact w.sum_statPosDist_eq_one

theorem statEigVec_isProbDist : IsProbDist w.statEigVec := by
  rw [isProbDist_def]
  refine ⟨fun ⟨x, j⟩ ↦ ?_, w.sum_statEigVec_eq_one⟩
  rw [statEigVec_apply]
  refine mul_nonneg (w.statPosDist_pos x).le ?_
  cases j with
  | L =>
    rw [rightEig1_L]
    exact div_nonneg (w.pR_pos x).le (w.one_sub_nu2_pos x).le
  | R =>
    rw [rightEig1_R]
    exact div_nonneg (sub_nonneg.mpr (w.pL_lt_one x).le) (w.one_sub_nu2_pos x).le

/-- **Equation (11)**: Total coordinate sum of `a_m`, `b_m`, and `u_{±m}`
vanishes (`∑_{x, J} u_m(x, J) = 0`). -/
theorem sum_modeVecA_eq_zero (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) × CoinDir, w.modeVecA m s = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [sum_coinDir]
  simp [modeVecA_apply]
  ring

theorem sum_modeVecB_eq_zero (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) × CoinDir, w.modeVecB m s = 0 := by
  rw [modeVecB_def, sum_shiftOp_mulVec, w.sum_modeVecA_eq_zero]

theorem sum_modeEigVecPlus_eq_zero (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) × CoinDir, w.modeEigVecPlus m s = 0 := by
  rw [modeEigVecPlus_def]
  simp only [Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    w.sum_modeVecA_eq_zero, w.sum_modeVecB_eq_zero, mul_zero, add_zero]

theorem sum_modeEigVecMinus_eq_zero (m : Fin (n + 1)) :
    ∑ s : Fin (n + 1) × CoinDir, w.modeEigVecMinus m s = 0 := by
  rw [modeEigVecMinus_def]
  simp only [Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    w.sum_modeVecA_eq_zero, w.sum_modeVecB_eq_zero, mul_zero, add_zero]

/-! ### 3. Complete Eigenbasis and `Theorem 4.4` -/

/-- Index set `{0, +1, ..., +n, -1, ..., -n, n + 1}` (shifted to `0`-indexed `Fin n`) of the
`2(n + 1)` simple eigenvalues and eigenvectors of `U` in `Theorem 4.4`. -/
inductive EigenIdx (n : ℕ) : Type
  | zero
  | plus (m : Fin n)
  | minus (m : Fin n)
  | last
  deriving DecidableEq

/-- Equivalence between `EigenIdx n` and `(Unit ⊕ Fin n) ⊕ (Fin n ⊕ Unit)`. -/
private def eigenIdxEquiv (n : ℕ) : EigenIdx n ≃ (Unit ⊕ Fin n) ⊕ (Fin n ⊕ Unit) where
  toFun
    | .zero => Sum.inl (Sum.inl ())
    | .plus m => Sum.inl (Sum.inr m)
    | .minus m => Sum.inr (Sum.inl m)
    | .last => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl ()) => .zero
    | Sum.inl (Sum.inr m) => .plus m
    | Sum.inr (Sum.inl m) => .minus m
    | Sum.inr (Sum.inr ()) => .last
  left_inv idx := by cases idx <;> rfl
  right_inv s := by rcases s with (⟨⟩ | m) | (m | ⟨⟩) <;> rfl

instance (n : ℕ) : Fintype (EigenIdx n) where
  elems :=
    {.zero, .last} ∪ (Finset.univ.image EigenIdx.plus ∪ Finset.univ.image EigenIdx.minus)
  complete idx := by cases idx <;> simp

instance (n : ℕ) : Nonempty (EigenIdx n) := ⟨.zero⟩

@[simp]
theorem card_eigenIdx (n : ℕ) : Fintype.card (EigenIdx n) = 2 * (n + 1) := by
  rw [Fintype.card_congr (eigenIdxEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The `2(n + 1)` eigenvalues `μ_0, μ_{+m}, μ_{-m}, μ_{n+1}` of `U` in `Theorem 4.4`. -/
def eigenVal : EigenIdx n → ℝ
  | .zero => 1
  | .plus m => w.rootPlus m.castSucc
  | .minus m => w.rootMinus m.castSucc
  | .last => w.nu2Const

/-- Definitional expansion of `CRWPath.eigenVal`. -/
theorem eigenVal_def (idx : EigenIdx n) :
    w.eigenVal idx = match idx with
      | .zero => 1
      | .plus m => w.rootPlus m.castSucc
      | .minus m => w.rootMinus m.castSucc
      | .last => w.nu2Const := by
  cases idx <;> rfl

/-- The `2(n + 1)` eigenvectors `u_0, u_{+m}, u_{-m}, u_{n+1}` of `U` in `Theorem 4.4`. -/
def eigenVec : EigenIdx n → StateSpace n
  | .zero => w.statEigVec
  | .plus m => w.modeEigVecPlus m.castSucc
  | .minus m => w.modeEigVecMinus m.castSucc
  | .last => w.modeVecA ⟨n, Nat.lt_succ_self n⟩

/-- Definitional expansion of `CRWPath.eigenVec`. -/
theorem eigenVec_def (idx : EigenIdx n) :
    w.eigenVec idx = match idx with
      | .zero => w.statEigVec
      | .plus m => w.modeEigVecPlus m.castSucc
      | .minus m => w.modeEigVecMinus m.castSucc
      | .last => w.modeVecA ⟨n, Nat.lt_succ_self n⟩ := by
  cases idx <;> rfl

theorem evolOp_mulVec_eigenVec {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (idx : EigenIdx n) :
    w.evolOp *ᵥ w.eigenVec idx = w.eigenVal idx • w.eigenVec idx := by
  cases idx with
  | zero =>
    simpa [eigenVal, eigenVec] using evolOp_mulVec_statEigVec hiso
  | plus m =>
    exact evolOp_mulVec_modeEigVecPlus hiso hb m.castSucc
  | minus m =>
    exact evolOp_mulVec_modeEigVecMinus hiso hb m.castSucc
  | last =>
    dsimp [eigenVal, eigenVec]
    rw [evolOp_mulVec_modeVecA hiso,
      w.modeVecB_eq_modeVecA_of_jacobiEigVal_eq_neg_one w.jacobiEigVal_last_eq_neg_one]

theorem abs_eigenVal_lt_one_of_ne_zero (hb : w.SatisfiesDiscBounds)
    {idx : EigenIdx n} (hidx : idx ≠ .zero) :
    |w.eigenVal idx| < 1 := by
  cases idx with
  | zero => exact absurd rfl hidx
  | plus m => exact w.abs_rootPlus_lt_one hb (m := m.castSucc) m.isLt
  | minus m => exact w.abs_rootMinus_lt_one hb (m := m.castSucc) m.isLt
  | last => exact w.abs_nu2Const_lt_one

/-- All `2(n + 1)` eigenvalues `w.eigenVal idx` are pairwise distinct. -/
theorem eigenVal_injective (hb : w.SatisfiesDiscBounds) :
    Function.Injective w.eigenVal := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | plus m =>
      have h := (abs_lt.mp (w.abs_rootPlus_lt_one hb (m := m.castSucc) m.isLt)).2
      dsimp [eigenVal] at hij; linarith
    | minus m =>
      have h := (abs_lt.mp (w.abs_rootMinus_lt_one hb (m := m.castSucc) m.isLt)).2
      dsimp [eigenVal] at hij; linarith
    | last =>
      dsimp [eigenVal] at hij; linarith [w.nu2Const_lt_one]
  | plus m₁ =>
    cases j with
    | zero =>
      have h := (abs_lt.mp (w.abs_rootPlus_lt_one hb (m := m₁.castSucc) m₁.isLt)).2
      dsimp [eigenVal] at hij; linarith
    | plus m₂ =>
      have hm := w.rootPlus_injective hb hij
      exact congrArg EigenIdx.plus (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) hm))
    | minus m₂ =>
      exact absurd hij (w.rootPlus_ne_rootMinus hb (m₁ := m₁.castSucc) (m₂ := m₂.castSucc)
        m₁.isLt m₂.isLt)
    | last =>
      exact absurd hij (w.rootPlus_ne_nu2Const hb (m := m₁.castSucc) m₁.isLt)
  | minus m₁ =>
    cases j with
    | zero =>
      have h := (abs_lt.mp (w.abs_rootMinus_lt_one hb (m := m₁.castSucc) m₁.isLt)).2
      dsimp [eigenVal] at hij; linarith
    | plus m₂ =>
      exact absurd hij.symm (w.rootPlus_ne_rootMinus hb (m₁ := m₂.castSucc) (m₂ := m₁.castSucc)
        m₂.isLt m₁.isLt)
    | minus m₂ =>
      have hm := w.rootMinus_injective hb hij
      exact congrArg EigenIdx.minus (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) hm))
    | last =>
      exact absurd hij (w.rootMinus_ne_nu2Const hb (m := m₁.castSucc) m₁.isLt)
  | last =>
    cases j with
    | zero =>
      dsimp [eigenVal] at hij; linarith [w.nu2Const_lt_one]
    | plus m₂ =>
      exact absurd hij.symm (w.rootPlus_ne_nu2Const hb (m := m₂.castSucc) m₂.isLt)
    | minus m₂ =>
      exact absurd hij.symm (w.rootMinus_ne_nu2Const hb (m := m₂.castSucc) m₂.isLt)
    | last => rfl

theorem eigenVec_ne_zero (idx : EigenIdx n) :
    w.eigenVec idx ≠ 0 := by
  cases idx with
  | zero =>
    intro h0
    dsimp [eigenVec] at h0
    have h1 := w.sum_statEigVec_eq_one
    simp [h0] at h1
  | plus m =>
    intro h0
    have hli : LinearIndependent ℝ ![w.modeVecA m.castSucc, w.modeVecB m.castSucc] := by
      by_contra hdep
      have hlam := (w.not_linearIndependent_modeVecA_modeVecB_iff m.castSucc).mp hdep
      linarith [w.neg_one_lt_jacobiEigVal_of_lt_last (m := m.castSucc) m.isLt]
    have hc := Fintype.linearIndependent_iff.mp hli (![1, w.rootPlus m.castSucc]) (by
      dsimp [eigenVec] at h0
      rw [modeEigVecPlus_def] at h0
      simpa [Fin.sum_univ_two] using h0) 0
    simp at hc
  | minus m =>
    intro h0
    have hli : LinearIndependent ℝ ![w.modeVecA m.castSucc, w.modeVecB m.castSucc] := by
      by_contra hdep
      have hlam := (w.not_linearIndependent_modeVecA_modeVecB_iff m.castSucc).mp hdep
      linarith [w.neg_one_lt_jacobiEigVal_of_lt_last (m := m.castSucc) m.isLt]
    have hc := Fintype.linearIndependent_iff.mp hli (![1, w.rootMinus m.castSucc]) (by
      dsimp [eigenVec] at h0
      rw [modeEigVecMinus_def] at h0
      simpa [Fin.sum_univ_two] using h0) 0
    simp at hc
  | last =>
    exact w.modeVecA_ne_zero ⟨n, Nat.lt_succ_self n⟩

/-- The `2(n + 1)` eigenvectors `w.eigenVec idx` are linearly independent in `StateSpace n`. -/
theorem eigenVec_linearIndependent {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) :
    LinearIndependent ℝ w.eigenVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx₀
  let f : StateSpace n →ₗ[ℝ] StateSpace n := Matrix.toLin' w.evolOp
  have hf_sub : ∀ (c : ℝ) (idx : EigenIdx n),
      (f - c • LinearMap.id : StateSpace n →ₗ[ℝ] StateSpace n) (w.eigenVec idx) =
        (w.eigenVal idx - c) • w.eigenVec idx := by
    intro c idx
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, f,
      Matrix.toLin'_apply, evolOp_mulVec_eigenVec hiso hb idx, sub_smul]
  let annih (l : List (EigenIdx n)) : StateSpace n →ₗ[ℝ] StateSpace n :=
    l.foldr (fun i acc ↦ (f - w.eigenVal i • LinearMap.id).comp acc) LinearMap.id
  have hannih_apply : ∀ (l : List (EigenIdx n)) (idx : EigenIdx n),
      annih l (w.eigenVec idx) =
        (l.map fun i ↦ w.eigenVal idx - w.eigenVal i).prod • w.eigenVec idx := by
    intro l
    induction l with
    | nil => intro idx; simp [annih]
    | cons i t ih =>
      intro idx
      dsimp only [annih, List.foldr_cons]
      rw [LinearMap.comp_apply, ih, map_smul, hf_sub, smul_smul, List.map_cons,
        List.prod_cons, mul_comm]
  let l : List (EigenIdx n) := (Finset.univ.erase idx₀).toList
  have h0 : annih l (∑ idx : EigenIdx n, g idx • w.eigenVec idx) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at h0
  simp_rw [map_smul, hannih_apply, smul_smul] at h0
  rw [Finset.sum_eq_single idx₀] at h0
  · rcases smul_eq_zero.mp h0 with hscal | hvec
    · refine (mul_eq_zero.mp hscal).resolve_right (List.prod_ne_zero ?_)
      intro hmem0
      obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem0
      have hi_ne : i ≠ idx₀ := (Finset.mem_erase.mp (Finset.mem_toList.mp hi_mem)).1
      exact hi_ne (w.eigenVal_injective hb (sub_eq_zero.mp hi_eq).symm)
    · exact absurd hvec (w.eigenVec_ne_zero idx₀)
  · intro idx _ hne
    have hmem : idx ∈ l := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ idx⟩)
    have hzero_mem : (0 : ℝ) ∈ l.map (fun i ↦ w.eigenVal idx - w.eigenVal i) :=
      List.mem_map.mpr ⟨idx, hmem, sub_self _⟩
    rw [List.prod_eq_zero hzero_mem, mul_zero, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem

/-- Complete eigenbasis `{u_0, u_{+m}, u_{-m}, u_{n+1}}` of `StateSpace n`. -/
def eigenBasis {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) : Module.Basis (EigenIdx n) ℝ (StateSpace n) :=
  basisOfLinearIndependentOfCardEqFinrank (eigenVec_linearIndependent hiso hb) (by
    rw [card_eigenIdx, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, card_coinDir]
    omega)

@[simp]
theorem eigenBasis_apply {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (idx : EigenIdx n) :
    eigenBasis hiso hb idx = w.eigenVec idx := by
  rw [eigenBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **Theorem 4.4**: Under `Assumption 4.1` (`IsIsospectralCoin`) and
`Assumption 4.3` (`SatisfiesDiscBounds`), every eigenvalue of `U` is simple (equal to a unique
`w.eigenVal idx` with `1`-dimensional eigenspace spanned by `w.eigenVec idx`), and the `2(n + 1)`
eigenvalues and eigenvectors are given explicitly by `(1)` `μ_0 = 1, u_0`, `(2)` `μ_{±m}, u_{±m}`,
and `(3)` `μ_{n+1} = ν_2, u_{n+1} = a_{n+1} = ∑_x ((-1)^x / √(n + 1)) |x⟩ ⊗ |w_2⟩`. -/
theorem main_spectral_theorem {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) :
    (∀ (μ : ℝ) (ψ : StateSpace n), ψ ≠ 0 → w.evolOp *ᵥ ψ = μ • ψ →
      ∃! idx : EigenIdx n, μ = w.eigenVal idx ∧ ∃ c : ℝ, ψ = c • w.eigenVec idx) ∧
    (w.eigenVal .zero = 1 ∧ w.eigenVec .zero = w.statEigVec) ∧
    (∀ m : Fin n,
      w.eigenVal (.plus m) = w.rootPlus m.castSucc ∧
      w.eigenVec (.plus m) = w.modeEigVecPlus m.castSucc ∧
      w.eigenVal (.minus m) = w.rootMinus m.castSucc ∧
      w.eigenVec (.minus m) = w.modeEigVecMinus m.castSucc) ∧
    (w.eigenVal .last = w.nu2Const ∧
      w.eigenVec .last = w.modeVecA ⟨n, Nat.lt_succ_self n⟩ ∧
      w.eigenVec .last = tensorState (altJacobiVec n) (fun _ ↦ rightEig2)) := by
  refine ⟨?_, ⟨rfl, rfl⟩, fun m ↦ ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, w.modeVecA_last_eq_altEigenVec⟩⟩
  intro μ ψ hψ0 hψ
  let b := eigenBasis hiso hb
  have hrep : ∑ idx : EigenIdx n, b.coord idx ψ • w.eigenVec idx = ψ := by
    simpa [b] using b.sum_repr ψ
  have hUrep : w.evolOp *ᵥ ψ =
      ∑ idx : EigenIdx n, (w.eigenVal idx * b.coord idx ψ) • w.eigenVec idx := by
    conv_lhs => rw [← hrep]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.mulVec_smul, evolOp_mulVec_eigenVec hiso hb idx, smul_smul, mul_comm]
  have hmurep : μ • ψ =
      ∑ idx : EigenIdx n, (μ * b.coord idx ψ) • w.eigenVec idx := by
    conv_lhs => rw [← hrep]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_smul]
  have hcoord : ∀ idx : EigenIdx n, (μ - w.eigenVal idx) * b.coord idx ψ = 0 := by
    intro idx
    have h0 : ∑ i : EigenIdx n, ((μ - w.eigenVal i) * b.coord i ψ) • w.eigenVec i = 0 := by
      have hsub : μ • ψ - w.evolOp *ᵥ ψ = 0 := sub_eq_zero.mpr hψ.symm
      rw [hmurep, hUrep, ← Finset.sum_sub_distrib] at hsub
      simpa only [sub_smul, sub_mul] using hsub
    exact Fintype.linearIndependent_iff.mp (eigenVec_linearIndependent hiso hb) _ h0 idx
  have hex_idx : ∃ idx : EigenIdx n, b.coord idx ψ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hψ0
    rw [← hrep]
    refine Finset.sum_eq_zero fun idx _ ↦ by simp [hall0 idx]
  obtain ⟨idx₀, hidx₀⟩ := hex_idx
  have hμ_eq : μ = w.eigenVal idx₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hcoord idx₀)).resolve_right hidx₀)
  have hother0 : ∀ idx : EigenIdx n, idx ≠ idx₀ → b.coord idx ψ = 0 := by
    intro idx hne
    have hneμ : μ - w.eigenVal idx ≠ 0 := by
      rw [hμ_eq]
      exact sub_ne_zero.mpr fun h ↦ hne (w.eigenVal_injective hb h.symm)
    exact (mul_eq_zero.mp (hcoord idx)).resolve_left hneμ
  refine ⟨idx₀, ⟨hμ_eq, b.coord idx₀ ψ, ?_⟩, ?_⟩
  · conv_lhs => rw [← hrep]
    exact Finset.sum_eq_single idx₀ (fun idx _ hne ↦ by rw [hother0 idx hne, zero_smul])
      (fun hmem ↦ absurd (Finset.mem_univ idx₀) hmem)
  · rintro idx' ⟨hμ', _⟩
    exact w.eigenVal_injective hb (hμ'.symm.trans hμ_eq)

/-! ### 4. Spectral Expansion of `U^t` and Limiting Distribution (`Corollary 4.5`) -/

/-- Spectral expansion `U ψ = ∑_m μ_m ⟨q_m | ψ⟩ u_m` (line 531 of `main.tex`). -/
theorem evolOp_mulVec_eq_sum_eigenBasis {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (ψ : StateSpace n) :
    w.evolOp *ᵥ ψ =
      ∑ idx : EigenIdx n,
        (w.eigenVal idx * (eigenBasis hiso hb).coord idx ψ) • w.eigenVec idx := by
  let b := eigenBasis hiso hb
  have hrep : ∑ idx : EigenIdx n, b.coord idx ψ • w.eigenVec idx = ψ := by
    simpa [b] using b.sum_repr ψ
  conv_lhs => rw [← hrep]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Matrix.mulVec_smul, evolOp_mulVec_eigenVec hiso hb idx, smul_smul, mul_comm]

/-- Power spectral expansion `U^t ψ = ∑_m μ_m^t ⟨q_m | ψ⟩ u_m` (line 532 of `main.tex`). -/
theorem evolOp_pow_mulVec_eq_sum_eigenBasis {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) (t : ℕ) (ψ : StateSpace n) :
    (w.evolOp ^ t) *ᵥ ψ =
      ∑ idx : EigenIdx n,
        ((w.eigenVal idx) ^ t * (eigenBasis hiso hb).coord idx ψ) • w.eigenVec idx := by
  induction t with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, one_mul]
    simpa using ((eigenBasis hiso hb).sum_repr ψ).symm
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.mulVec_smul, evolOp_mulVec_eigenVec hiso hb idx, smul_smul]
    congr 1
    rw [pow_succ']
    ring

theorem sum_eigenVec_eq_zero_of_ne_zero {idx : EigenIdx n} (hidx : idx ≠ .zero) :
    ∑ s : Fin (n + 1) × CoinDir, w.eigenVec idx s = 0 := by
  cases idx with
  | zero => exact absurd rfl hidx
  | plus m => exact w.sum_modeEigVecPlus_eq_zero m.castSucc
  | minus m => exact w.sum_modeEigVecMinus_eq_zero m.castSucc
  | last => exact w.sum_modeVecA_eq_zero ⟨n, Nat.lt_succ_self n⟩

/-- Any state `φ` with total sum `1` (in particular any probability distribution) has
`u_0`-coordinate `α_0 = 1` in `eigenBasis` (line 546 of `main.tex`). -/
theorem coord_zero_eq_one_of_sum_eq_one {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) {φ : StateSpace n}
    (hsum : ∑ s : Fin (n + 1) × CoinDir, φ s = 1) :
    (eigenBasis hiso hb).coord .zero φ = 1 := by
  let b := eigenBasis hiso hb
  have hrep : ∑ idx : EigenIdx n, b.coord idx φ • w.eigenVec idx = φ := by
    simpa [b] using b.sum_repr φ
  have htot : ∑ s : Fin (n + 1) × CoinDir,
      (∑ idx : EigenIdx n, b.coord idx φ • w.eigenVec idx) s = 1 := by
    rw [hrep]; exact hsum
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at htot
  rw [Finset.sum_comm] at htot
  simp_rw [← Finset.mul_sum] at htot
  rw [Finset.sum_eq_single .zero] at htot
  · simpa [eigenVec, w.sum_statEigVec_eq_one] using htot
  · intro idx _ hidx
    rw [w.sum_eigenVec_eq_zero_of_ne_zero hidx, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Limiting position distribution `p_{∞,n}(x) = v_0(x)` (`Eqs. (14)–(15)`). -/
def limitingDist (x : Fin (n + 1)) : ℝ :=
  w.statPosDist x

/-- Definitional expansion of `CRWPath.limitingDist`. -/
theorem limitingDist_def (x : Fin (n + 1)) :
    w.limitingDist x = w.statPosDist x := by rfl

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun t : ℕ ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem tendsto_evolOp_pow_mulVec_apply {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) {φ : StateSpace n}
    (hsum : ∑ s : Fin (n + 1) × CoinDir, φ s = 1) (s : Fin (n + 1) × CoinDir) :
    Filter.Tendsto (fun t : ℕ ↦ ((w.evolOp ^ t) *ᵥ φ) s)
      Filter.atTop (nhds (w.statEigVec s)) := by
  let b := eigenBasis hiso hb
  have hcoord0 : b.coord .zero φ = 1 := coord_zero_eq_one_of_sum_eq_one hiso hb hsum
  have hrew : (fun t : ℕ ↦ ((w.evolOp ^ t) *ᵥ φ) s) =
      fun t : ℕ ↦ ∑ idx : EigenIdx n,
        ((w.eigenVal idx) ^ t * b.coord idx φ) * w.eigenVec idx s := by
    funext t
    rw [evolOp_pow_mulVec_eq_sum_eigenBasis hiso hb t φ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [b]
  have htarget : w.statEigVec s =
      ∑ idx : EigenIdx n,
        (if idx = .zero then (1 : ℝ) else 0) * w.eigenVec idx s := by
    rw [Finset.sum_eq_single .zero]
    · simp [eigenVec]
    · intro idx _ hidx; simp [hidx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hrew, htarget]
  refine tendsto_finset_sum_real Finset.univ _ _ fun idx _ ↦ ?_
  by_cases hidx : idx = .zero
  · subst hidx
    simp only [↓reduceIte, eigenVal, one_pow, hcoord0, mul_one]
    exact tendsto_const_nhds
  · simp only [hidx, ↓reduceIte, zero_mul]
    have hlt : ‖w.eigenVal idx‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact w.abs_eigenVal_lt_one_of_ne_zero hb hidx
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (w.eigenVal idx) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
    have hscal : Filter.Tendsto
        (fun t : ℕ ↦ ((w.eigenVal idx) ^ t * b.coord idx φ) * w.eigenVec idx s)
        Filter.atTop (nhds 0) := by
      simpa using (hpow.mul_const (b.coord idx φ)).mul_const (w.eigenVec idx s)
    exact hscal

/-- Convergence `lim_{t → ∞} U^t φ = u_0` (`Eq. (16)`, line 551 of `main.tex`). -/
theorem tendsto_evolOp_pow_mulVec {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) {φ : StateSpace n}
    (hsum : ∑ s : Fin (n + 1) × CoinDir, φ s = 1) :
    Filter.Tendsto (fun t : ℕ ↦ (w.evolOp ^ t) *ᵥ φ) Filter.atTop (nhds w.statEigVec) :=
  tendsto_pi_nhds.mpr fun s ↦ tendsto_evolOp_pow_mulVec_apply hiso hb hsum s

/-- **Corollary 4.5**: For any initial probability distribution `φ` on
`V_{n+1} × {L, R}`, the position distribution at time `t` converges to `p_{∞,n}(x) = v_0(x)`
(`Eqs. (14)–(15)`). -/
theorem tendsto_posProb_evolOp_pow {w : CRWPath n} (hiso : w.IsIsospectralCoin)
    (hb : w.SatisfiesDiscBounds) {φ : StateSpace n} (hφ : IsProbDist φ) (x : Fin (n + 1)) :
    Filter.Tendsto (fun t : ℕ ↦ posProb ((w.evolOp ^ t) *ᵥ φ) x)
      Filter.atTop (nhds (w.limitingDist x)) := by
  have hsum : ∑ s : Fin (n + 1) × CoinDir, φ s = 1 := ((isProbDist_def φ).mp hφ).2
  have hL := tendsto_evolOp_pow_mulVec_apply hiso hb hsum (x, .L)
  have hR := tendsto_evolOp_pow_mulVec_apply hiso hb hsum (x, .R)
  have hsum_lim : Filter.Tendsto (fun t : ℕ ↦ posProb ((w.evolOp ^ t) *ᵥ φ) x)
      Filter.atTop (nhds (w.statEigVec (x, .L) + w.statEigVec (x, .R))) := by
    simpa only [posProb_def] using hL.add hR
  have hpos : w.statEigVec (x, .L) + w.statEigVec (x, .R) = w.limitingDist x := by
    rw [← posProb_def, w.posProb_statEigVec x, limitingDist]
  rwa [hpos] at hsum_lim

end CRWPath

end

end Papers.arxiv_2310_20220
