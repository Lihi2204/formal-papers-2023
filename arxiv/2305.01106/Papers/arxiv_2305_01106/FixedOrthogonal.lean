module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Papers.arxiv_2305_01106.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed Orthogonal MIMO Channel: Hadamard Reduction and KKT Optimality

This module formalizes the Hadamard determinant reduction, separable log-sum-rate objective,
Lagrangian partial derivatives, Karush–Kuhn–Tucker (KKT) necessary and sufficient conditions,
and Theorem 1 closed-form optimal power allocation for fixed orthogonal MIMO channels under joint
TPC and PGPC from Khojastehnia, Lambadaris, Gohary, and Loyka (`arXiv:2305.01106v1`), Section III
and Appendix A, under standard Lean axioms.

## Main declarations

- **Hadamard Determinant Reduction (Appendix A)**:
  `fixedOrthogonalObj`, `re_det_one_add_diagonal_mul_le_prod_diag`,
  `fixedMimoRate_diagonal_le_fixedOrthogonalObj`, `fixedMimoRate_diagonal_diagonal`.
- **Lagrangian & KKT Theory (Section III & Appendix A)**:
  `fixedOrthogonalLagrangian`, `hasDerivAt_fixedOrthogonalLagrangian_update`,
  `IsFixedOrthogonalKKT`, `fixedOrthogonalOPA`, `fixedOrthogonalOptimalCov`,
  `fixedOrthogonalDualEta`, `fixedOrthogonalOPA_piecewise`, `fixedOrthogonalOPA_mono_gain`,
  `eq_fixedOrthogonalOPA_of_kkt`, `isFixedOrthogonalKKT_fixedOrthogonalOPA`,
  `isMaxOn_fixedOrthogonalObj_of_kkt`, `eq_of_isMaxOn_fixedOrthogonalObj`,
  `isMaxOn_fixedMimoRate_diagonal_of_kkt`.

## Source correspondence

- Section III Theorem 1
  and Appendix A (`\label{eq.C*-simplified}`–`\label{eq.combinded-p_i}`):
  `fixedMimoRate_diagonal_le_fixedOrthogonalObj`, `fixedOrthogonalLagrangian`,
  `hasDerivAt_fixedOrthogonalLagrangian_update`, `IsFixedOrthogonalKKT`, `fixedOrthogonalOPA`,
  `eq_fixedOrthogonalOPA_of_kkt`, `isMaxOn_fixedMimoRate_diagonal_of_kkt`.

## Formalization Notes

See `README.md#formalization-notes` and `FixedOrthogonalDual.lean` for the cross-group
monotonicity counterexample (`main.tex:194`) and Proposition 2 zero-target KKT dual erratum
(`main.tex:228`).
-/

public section

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2305_01106

/-! ### Section III & Appendix A: Hadamard Determinant Reduction -/

/-- Separable log-sum-rate objective $\sum_{i=1}^m \ln(1 + g_i p_i)$. -/
noncomputable def fixedOrthogonalObj {m : ℕ} (g p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Real.log (1 + g i * p i)

theorem fixedOrthogonalObj_def {m : ℕ} (g p : Fin m → ℝ) :
    fixedOrthogonalObj g p = ∑ i : Fin m, Real.log (1 + g i * p i) := by rfl

@[simp]
theorem fixedOrthogonalObj_zero_right {m : ℕ} (g : Fin m → ℝ) :
    fixedOrthogonalObj g 0 = 0 := by simp [fixedOrthogonalObj_def]

private lemma det_one_add_diagonal_mul_eq_sandwich {m : ℕ} (g : Fin m → ℝ)
    (hg : ∀ i : Fin m, 0 ≤ g i) (R : Matrix (Fin m) (Fin m) ℂ) :
    (1 + diagonal (fun i ↦ (g i : ℂ)) * R).det =
      (1 + diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)) * R *
        (diagonal (fun i ↦ (Real.sqrt (g i) : ℂ)))ᴴ).det := by
  let D_half : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))
  have hconj : D_halfᴴ = D_half := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D_half]
    · simp [D_half, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hsq : D_half * D_half = diagonal (fun i ↦ (g i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ by exact_mod_cast Real.mul_self_sqrt (hg i))
  rw [hconj, ← hsq, Matrix.mul_assoc, det_one_add_mul_comm D_half (D_half * R), Matrix.mul_assoc]

/-- Determinant Hadamard bound for an orthogonal channel Gram matrix $\mathbf{W} = \mathbf{D}(g_i)$
and a positive semidefinite transmit covariance matrix $\mathbf{R} \ge 0$:
$0 < \mathrm{Re}\det(\mathbf{I} + \mathbf{D}(g_i)\mathbf{R}) \le
\prod_{i=1}^m (1 + g_i \mathrm{Re}((\mathbf{R})_{ii}))$. -/
theorem re_det_one_add_diagonal_mul_le_prod_diag {m : ℕ} {g : Fin m → ℝ}
    (hg : ∀ i : Fin m, 0 ≤ g i) {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    0 < (1 + diagonal (fun i ↦ (g i : ℂ)) * R).det.re ∧
      (1 + diagonal (fun i ↦ (g i : ℂ)) * R).det.re ≤
        ∏ i : Fin m, (1 + g i * (R i i).re) := by
  let D_half : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i ↦ (Real.sqrt (g i) : ℂ))
  let A : Matrix (Fin m) (Fin m) ℂ := 1 + D_half * R * D_halfᴴ
  have hB_psd : (D_half * R * D_halfᴴ).PosSemidef := hR.mul_mul_conjTranspose_same D_half
  have hA_pd : A.PosDef :=
    (PosDef.one : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef).add_posSemidef hB_psd
  have hA_psd : A.PosSemidef := hA_pd.posSemidef
  have hdet_eq : (1 + diagonal (fun i ↦ (g i : ℂ)) * R).det = A.det :=
    det_one_add_diagonal_mul_eq_sandwich g hg R
  have hdet_pos : 0 < A.det.re := (Complex.pos_iff.mp hA_pd.det_pos).1
  have hdiag : ∀ i : Fin m, (A i i).re = 1 + g i * (R i i).re := by
    intro i
    have hconj : D_halfᴴ = D_half := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [D_half]
      · simp [D_half, diagonal_apply_ne _ hrc, diagonal_apply_ne _ (Ne.symm hrc)]
    have hii : (D_half * R * D_halfᴴ) i i =
        (Real.sqrt (g i) : ℂ) * R i i * (Real.sqrt (g i) : ℂ) := by
      rw [hconj]; simp [D_half, mul_diagonal, diagonal_mul]
    have hre : ((D_half * R * D_halfᴴ) i i).re = g i * (R i i).re := by
      rw [hii]
      have hcomm : (Real.sqrt (g i) : ℂ) * R i i * (Real.sqrt (g i) : ℂ) =
          ((Real.sqrt (g i) * Real.sqrt (g i) : ℝ) : ℂ) * R i i := by push_cast; ring
      rw [hcomm, Real.mul_self_sqrt (hg i), Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    simp [A, hre]
  rw [hdet_eq]
  refine ⟨hdet_pos, ?_⟩
  simpa only [RCLike.re_to_complex, hdiag] using hA_psd.re_det_le_prod_re_diag

/-- Appendix A Hadamard reduction: for any orthogonal channel Gram matrix
$\mathbf{W} = \mathbf{D}(g_i)$ with $g_i \ge 0$ and any positive semidefinite covariance matrix
$\mathbf{R} \ge 0$,
$\ln|\mathbf{I} + \mathbf{D}(g_i)\mathbf{R}| \le
\sum_{i=1}^m \ln(1 + g_i \mathrm{Re}((\mathbf{R})_{ii}))$. -/
theorem fixedMimoRate_diagonal_le_fixedOrthogonalObj {m : ℕ} {g : Fin m → ℝ}
    (hg : ∀ i : Fin m, 0 ≤ g i) {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    fixedMimoRate (diagonal (fun i ↦ (g i : ℂ))) R ≤
      fixedOrthogonalObj g (fun i ↦ (R i i).re) := by
  obtain ⟨hdet_pos, hdet_le⟩ := re_det_one_add_diagonal_mul_le_prod_diag hg hR
  have hterm_pos : ∀ i : Fin m, 0 < 1 + g i * (R i i).re := fun i ↦ by
    have hrii : 0 ≤ (R i i).re := (Complex.nonneg_iff.mp (hR.diag_nonneg (i := i))).1
    have hmul : 0 ≤ g i * (R i i).re := mul_nonneg (hg i) hrii
    linarith
  rw [fixedMimoRate_def, fixedOrthogonalObj_def,
    ← Real.log_prod (fun i _ ↦ (hterm_pos i).ne')]
  exact Real.log_le_log hdet_pos hdet_le

/-- When both $\mathbf{W} = \mathbf{D}(g_i)$ and $\mathbf{R} = \mathbf{D}(p_i)$ are nonnegative
real diagonal matrices, $\ln|\mathbf{I} + \mathbf{D}(g_i)\mathbf{D}(p_i)| =
\sum_{i=1}^m \ln(1 + g_i p_i)$. -/
theorem fixedMimoRate_diagonal_diagonal {m : ℕ} {g p : Fin m → ℝ}
    (hg : ∀ i : Fin m, 0 ≤ g i) (hp : ∀ i : Fin m, 0 ≤ p i) :
    fixedMimoRate (diagonal (fun i ↦ (g i : ℂ))) (diagonal (fun i ↦ (p i : ℂ))) =
      fixedOrthogonalObj g p := by
  have hmat : (1 : Matrix (Fin m) (Fin m) ℂ) +
      diagonal (fun i ↦ (g i : ℂ)) * diagonal (fun i ↦ (p i : ℂ)) =
      diagonal (fun i ↦ ((1 + g i * p i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hterm_pos : ∀ i : Fin m, 0 < 1 + g i * p i := fun i ↦ by
    have := mul_nonneg (hg i) (hp i); linarith
  rw [fixedMimoRate_def, fixedOrthogonalObj_def, hmat, det_diagonal,
    ← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod (fun i _ ↦ (hterm_pos i).ne')]

/-! ### Lagrangian, Partial Derivatives, and KKT (`\eqref{eq.Lagrange}`–`\eqref{eq.KKT4}`) -/

/-- The Lagrangian function for the fixed orthogonal MIMO power allocation problem. -/
noncomputable def fixedOrthogonalLagrangian {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ) : ℝ :=
  -fixedOrthogonalObj g p + μ * ((∑ i : Fin m, p i) - cfg.totalPower) +
    (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j)) - ∑ i : Fin m, η i * p i

theorem fixedOrthogonalLagrangian_def {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ) :
    fixedOrthogonalLagrangian cfg g p μ lam η =
      -fixedOrthogonalObj g p + μ * ((∑ i : Fin m, p i) - cfg.totalPower) +
        (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j)) -
        ∑ i : Fin m, η i * p i := by rfl

/-- Partial derivative of `fixedOrthogonalLagrangian` with respect to coordinate $p_i$ for
$i \in I(j)$ (`\eqref{eq.KKT1}`):
$\frac{\partial L}{\partial p_i} = -\frac{g_i}{1 + g_i p_i} + \mu + \lambda_j - \eta_i$. -/
theorem hasDerivAt_fixedOrthogonalLagrangian_update {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ)
    {j : Fin s} {i : Fin m} (hi : i ∈ cfg.groups j) (hden : 1 + g i * p i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ fixedOrthogonalLagrangian cfg g (Function.update p i t) μ lam η)
      (-g i / (1 + g i * p i) + μ + lam j - η i) (p i) := by
  have hL_eq : (fun t : ℝ ↦ fixedOrthogonalLagrangian cfg g (Function.update p i t) μ lam η) =
      fun t : ℝ ↦
        (-Real.log (1 + g i * t) + (μ + lam j - η i) * t) +
        ((-∑ k ∈ Finset.univ.erase i, Real.log (1 + g k * p k)) +
          μ * ((∑ k ∈ Finset.univ.erase i, p k) - cfg.totalPower) +
          (∑ u : Fin s, lam u * ((∑ k ∈ (cfg.groups u).erase i, p k) - cfg.groupPower u)) -
          ∑ k ∈ Finset.univ.erase i, η k * p k) := by
    funext t
    rw [fixedOrthogonalLagrangian_def, fixedOrthogonalObj_def]
    have hlog : (∑ k : Fin m, Real.log (1 + g k * Function.update p i t k)) =
        Real.log (1 + g i * t) + ∑ k ∈ Finset.univ.erase i, Real.log (1 + g k * p k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have htot : (∑ k : Fin m, Function.update p i t k) =
        t + ∑ k ∈ Finset.univ.erase i, p k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hη : (∑ k : Fin m, η k * Function.update p i t k) =
        η i * t + ∑ k ∈ Finset.univ.erase i, η k * p k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hgrp : (∑ u : Fin s, lam u *
          ((∑ k ∈ cfg.groups u, Function.update p i t k) - cfg.groupPower u)) =
        lam j * t +
          ∑ u : Fin s, lam u * ((∑ k ∈ (cfg.groups u).erase i, p k) - cfg.groupPower u) := by
      have hterm : ∀ u : Fin s,
          lam u * ((∑ k ∈ cfg.groups u, Function.update p i t k) - cfg.groupPower u) =
            (if u = j then lam j * t else 0) +
              lam u * ((∑ k ∈ (cfg.groups u).erase i, p k) - cfg.groupPower u) := by
        intro u
        by_cases huj : u = j
        · subst huj
          have hsub : (∑ k ∈ cfg.groups u, Function.update p i t k) =
              t + ∑ k ∈ (cfg.groups u).erase i, p k := by
            rw [← Finset.add_sum_erase _ _ hi, Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun k hk ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          simp only [↓reduceIte, hsub]; ring
        · have hnot : i ∉ cfg.groups u := fun hmem ↦ huj (cfg.eq_of_mem_groups hmem hi)
          have hsub : (∑ k ∈ cfg.groups u, Function.update p i t k) =
              ∑ k ∈ (cfg.groups u).erase i, p k := by
            rw [Finset.erase_eq_of_notMem hnot]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hki : k ≠ i := fun h ↦ hnot (h ▸ hk)
            rw [Function.update_of_ne hki]
          simp only [huj, ↓reduceIte, zero_add, hsub]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlog, htot, hη, hgrp]; ring
  rw [hL_eq]
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + g i * t) (g i) (p i) := by
    simpa using ((hasDerivAt_id (p i)).const_mul (g i)).const_add 1
  have hlogd : HasDerivAt (fun t : ℝ ↦ -Real.log (1 + g i * t)) (-(g i / (1 + g i * p i))) (p i) :=
    (hinner.log hden).neg
  have hlind : HasDerivAt (fun t : ℝ ↦ (μ + lam j - η i) * t) (μ + lam j - η i) (p i) := by
    simpa using (hasDerivAt_id (p i)).const_mul (μ + lam j - η i)
  have hsum := (hlogd.add hlind).add_const
    ((-∑ k ∈ Finset.univ.erase i, Real.log (1 + g k * p k)) +
      μ * ((∑ k ∈ Finset.univ.erase i, p k) - cfg.totalPower) +
      (∑ u : Fin s, lam u * ((∑ k ∈ (cfg.groups u).erase i, p k) - cfg.groupPower u)) -
      ∑ k ∈ Finset.univ.erase i, η k * p k)
  convert hsum using 1
  ring

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for maximizing
$\sum_{i=1}^m \ln(1 + g_i p_i)$ over $p \in S_P$. -/
def IsFixedOrthogonalKKT {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ) : Prop :=
  (∀ j : Fin s, ∀ i ∈ cfg.groups j, -g i / (1 + g i * p i) + μ + lam j - η i = 0) ∧
    (μ * ((∑ i : Fin m, p i) - cfg.totalPower) = 0 ∧
      (∀ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j) = 0) ∧
      (∀ i : Fin m, η i * p i = 0)) ∧
    (0 ≤ μ ∧ (∀ j : Fin s, 0 ≤ lam j) ∧ (∀ i : Fin m, 0 ≤ η i)) ∧
    p ∈ cfg.feasiblePowerSet

theorem isFixedOrthogonalKKT_def {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ) :
    IsFixedOrthogonalKKT cfg g p μ lam η =
      ((∀ j : Fin s, ∀ i ∈ cfg.groups j, -g i / (1 + g i * p i) + μ + lam j - η i = 0) ∧
        (μ * ((∑ i : Fin m, p i) - cfg.totalPower) = 0 ∧
          (∀ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j) = 0) ∧
          (∀ i : Fin m, η i * p i = 0)) ∧
        (0 ≤ μ ∧ (∀ j : Fin s, 0 ≤ lam j) ∧ (∀ i : Fin m, 0 ≤ η i)) ∧
        p ∈ cfg.feasiblePowerSet) := by rfl

@[simp, grind =]
theorem isFixedOrthogonalKKT_iff {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (η : Fin m → ℝ) :
    IsFixedOrthogonalKKT cfg g p μ lam η ↔
      (∀ j : Fin s, ∀ i ∈ cfg.groups j, -g i / (1 + g i * p i) + μ + lam j - η i = 0) ∧
        (μ * ((∑ i : Fin m, p i) - cfg.totalPower) = 0 ∧
          (∀ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j) = 0) ∧
          (∀ i : Fin m, η i * p i = 0)) ∧
        (0 ≤ μ ∧ (∀ j : Fin s, 0 ≤ lam j) ∧ (∀ i : Fin m, 0 ≤ η i)) ∧
        p ∈ cfg.feasiblePowerSet := Iff.rfl

/-- Closed-form optimal power allocation $p_i^* = ((\mu + \lambda_j)^{-1} - g_i^{-1})_+$ for
transmit antenna $i$ belonging to group $j = \mathrm{groupOf}(i)$. -/
noncomputable def fixedOrthogonalOPA {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (i : Fin m) : ℝ :=
  max 0 ((μ + lam (cfg.groupOf i))⁻¹ - (g i)⁻¹)

theorem fixedOrthogonalOPA_def {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) :
    fixedOrthogonalOPA cfg g μ lam =
      fun i ↦ max 0 ((μ + lam (cfg.groupOf i))⁻¹ - (g i)⁻¹) := by rfl

@[simp, grind =]
theorem fixedOrthogonalOPA_apply {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (i : Fin m) :
    fixedOrthogonalOPA cfg g μ lam i = max 0 ((μ + lam (cfg.groupOf i))⁻¹ - (g i)⁻¹) := by rfl

/-- For any antenna $i \in I(j)$, `fixedOrthogonalOPA` evaluates to
$\max(0, (\mu + \lambda_j)^{-1} - g_i^{-1})$. -/
theorem fixedOrthogonalOPA_of_mem {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) {j : Fin s} {i : Fin m} (hi : i ∈ cfg.groups j) :
    fixedOrthogonalOPA cfg g μ lam i = max 0 ((μ + lam j)⁻¹ - (g i)⁻¹) := by
  rw [fixedOrthogonalOPA_apply, cfg.groupOf_eq_iff.mpr hi]

theorem fixedOrthogonalOPA_nonneg {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (i : Fin m) :
    0 ≤ fixedOrthogonalOPA cfg g μ lam i := le_max_left _ _

/-- Piecewise characterization of $p_i^*$ for $i \in I(j)$. -/
theorem fixedOrthogonalOPA_piecewise {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) {j : Fin s} {i : Fin m} (hi : i ∈ cfg.groups j) :
    ((μ + lam j)⁻¹ ≤ (g i)⁻¹ → fixedOrthogonalOPA cfg g μ lam i = 0) ∧
      ((g i)⁻¹ < (μ + lam j)⁻¹ →
        fixedOrthogonalOPA cfg g μ lam i = (μ + lam j)⁻¹ - (g i)⁻¹) := by
  rw [fixedOrthogonalOPA_of_mem cfg g μ lam hi]
  exact ⟨fun hle ↦ max_eq_left (sub_nonpos.mpr hle),
    fun hlt ↦ max_eq_right (sub_nonneg.mpr hlt.le)⟩

/-- When $\lambda_j = 0$, `fixedOrthogonalOPA` reduces to `wfAlloc`. -/
@[simp]
theorem fixedOrthogonalOPA_zero_lam {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) : fixedOrthogonalOPA cfg g μ 0 = wfAlloc μ g := by
  ext i; simp [fixedOrthogonalOPA_apply, wfAlloc_apply]

/-- Within any antenna group $I(j)$, stronger streams receive at least as much power as weaker
streams: if $0 < g_{i_2} \le g_{i_1}$ for $i_1, i_2 \in I(j)$, then $p_{i_2}^* \le p_{i_1}^*$. -/
theorem fixedOrthogonalOPA_mono_gain {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) {j : Fin s} {i₁ i₂ : Fin m}
    (hi₁ : i₁ ∈ cfg.groups j) (hi₂ : i₂ ∈ cfg.groups j) (hg₂ : 0 < g i₂) (hle : g i₂ ≤ g i₁) :
    fixedOrthogonalOPA cfg g μ lam i₂ ≤ fixedOrthogonalOPA cfg g μ lam i₁ := by
  rw [fixedOrthogonalOPA_of_mem cfg g μ lam hi₁, fixedOrthogonalOPA_of_mem cfg g μ lam hi₂]
  exact max_le_max_left 0 (sub_le_sub_left (inv_anti₀ hg₂ hle) _)

/-- Under `IsFixedOrthogonalKKT` with $g_i > 0$, every group dual sum $\mu + \lambda_j$ is strictly
positive. -/
theorem mu_add_lam_pos_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i) (j : Fin s) :
    0 < μ + lam j := by
  rw [isFixedOrthogonalKKT_iff] at hkkt
  obtain ⟨i, hi⟩ := cfg.groups_nonempty j
  have hstat := hkkt.1 j i hi; rw [neg_div] at hstat
  have hpi : 0 ≤ p i := (cfg.mem_feasiblePowerSet_iff.mp hkkt.2.2.2).1 i
  have hηi : 0 ≤ η i := hkkt.2.2.1.2.2 i
  have hgi : 0 < g i := hg i
  have hdiv : 0 < g i / (1 + g i * p i) := by positivity
  linarith

/-- Under `IsFixedOrthogonalKKT` with $g_i > 0$, for every $i \in I(j)$,
$0 < \mu + \lambda_j - \eta_i$ and $p_i = (\mu + \lambda_j - \eta_i)^{-1} - g_i^{-1}$. -/
theorem eq_inv_sub_inv_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i)
    {j : Fin s} {i : Fin m} (hi : i ∈ cfg.groups j) :
    0 < μ + lam j - η i ∧ p i = (μ + lam j - η i)⁻¹ - (g i)⁻¹ := by
  rw [isFixedOrthogonalKKT_iff] at hkkt
  have hstat := hkkt.1 j i hi; rw [neg_div] at hstat
  have hpi : 0 ≤ p i := (cfg.mem_feasiblePowerSet_iff.mp hkkt.2.2.2).1 i
  have hgi : 0 < g i := hg i
  have hden : 0 < 1 + g i * p i := by positivity
  have hdiv : 0 < g i / (1 + g i * p i) := div_pos hgi hden
  have hpos : 0 < μ + lam j - η i := by linarith
  refine ⟨hpos, ?_⟩
  have heq : g i / (1 + g i * p i) = μ + lam j - η i := by linarith
  have hmul : (μ + lam j - η i) * (1 + g i * p i) = g i := by
    rw [← heq, div_mul_cancel₀ _ hden.ne']
  have h2 : g i * p i = g i * ((μ + lam j - η i)⁻¹ - (g i)⁻¹) := by
    calc g i * p i = (1 + g i * p i) - 1 := by ring
      _ = (1 + g i * p i) * ((μ + lam j - η i) * (μ + lam j - η i)⁻¹) - g i * (g i)⁻¹ := by
          rw [mul_inv_cancel₀ hpos.ne', mul_one, mul_inv_cancel₀ hgi.ne']
      _ = ((μ + lam j - η i) * (1 + g i * p i)) * (μ + lam j - η i)⁻¹ - g i * (g i)⁻¹ := by ring
      _ = g i * ((μ + lam j - η i)⁻¹ - (g i)⁻¹) := by rw [hmul, mul_sub]
  exact mul_left_cancel₀ hgi.ne' h2

/-- Appendix A KKT necessity: any primal-dual tuple $(p, \mu, \lambda, \eta)$ satisfying
`IsFixedOrthogonalKKT` with $g_i > 0$ forces $p = \mathrm{fixedOrthogonalOPA}(g, \mu, \lambda)$. -/
theorem eq_fixedOrthogonalOPA_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i) :
    p = fixedOrthogonalOPA cfg g μ lam := by
  ext i
  let j := cfg.groupOf i
  have hi : i ∈ cfg.groups j := cfg.mem_groups_groupOf i
  obtain ⟨_, hpi_eq⟩ := eq_inv_sub_inv_of_kkt hkkt hg hi
  rw [isFixedOrthogonalKKT_iff] at hkkt
  have hpi_nn : 0 ≤ p i := (cfg.mem_feasiblePowerSet_iff.mp hkkt.2.2.2).1 i
  have hηi_nn : 0 ≤ η i := hkkt.2.2.1.2.2 i
  have hcs_η : η i * p i = 0 := hkkt.2.1.2.2 i
  have hgi : 0 < g i := hg i
  rw [fixedOrthogonalOPA_of_mem cfg g μ lam hi]
  rcases eq_or_lt_of_le hpi_nn with hp0 | hp_pos
  · have hpi0 : p i = 0 := hp0.symm
    rw [hpi0]
    have hgi_eq : μ + lam j - η i = g i := inv_injective (by linarith)
    exact (max_eq_left (sub_nonpos.mpr (inv_anti₀ hgi (by linarith)))).symm
  · have hη0 : η i = 0 := (mul_eq_zero.mp hcs_η).resolve_right hp_pos.ne'
    rw [hη0, sub_zero] at hpi_eq; rw [hpi_eq]
    exact (max_eq_right (by linarith)).symm

/-- Canonical nonnegativity multiplier $\eta_i = \mu + \lambda_{\mathrm{groupOf}(i)} -
g_i / (1 + g_i p_i)$ recovered from stationarity. -/
noncomputable def fixedOrthogonalDualEta {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (i : Fin m) : ℝ :=
  μ + lam (cfg.groupOf i) - g i / (1 + g i * p i)

theorem fixedOrthogonalDualEta_apply {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g p : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) (i : Fin m) :
    fixedOrthogonalDualEta cfg g p μ lam i =
      μ + lam (cfg.groupOf i) - g i / (1 + g i * p i) := by rfl

/-- Appendix A KKT sufficiency for `fixedOrthogonalOPA`. -/
theorem isFixedOrthogonalKKT_fixedOrthogonalOPA {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ}
    (hg : ∀ i : Fin m, 0 < g i) (hμ : 0 ≤ μ) (hlam : ∀ j : Fin s, 0 ≤ lam j)
    (hpos : ∀ j : Fin s, 0 < μ + lam j)
    (hp : fixedOrthogonalOPA cfg g μ lam ∈ cfg.feasiblePowerSet)
    (hcs_μ : μ * ((∑ i : Fin m, fixedOrthogonalOPA cfg g μ lam i) - cfg.totalPower) = 0)
    (hcs_lam : ∀ j : Fin s,
      lam j * ((∑ i ∈ cfg.groups j, fixedOrthogonalOPA cfg g μ lam i) - cfg.groupPower j) = 0) :
    IsFixedOrthogonalKKT cfg g (fixedOrthogonalOPA cfg g μ lam) μ lam
      (fixedOrthogonalDualEta cfg g (fixedOrthogonalOPA cfg g μ lam) μ lam) := by
  let p := fixedOrthogonalOPA cfg g μ lam
  let η := fixedOrthogonalDualEta cfg g p μ lam
  have hη_prop : ∀ i : Fin m, 0 ≤ η i ∧ η i * p i = 0 := by
    intro i
    let j := cfg.groupOf i
    have hgi : 0 < g i := hg i
    have hμlam : 0 < μ + lam j := hpos j
    rcases le_or_gt ((μ + lam j)⁻¹ - (g i)⁻¹) 0 with hle | hgt
    · have hpi0 : p i = 0 := by simpa [p, j, fixedOrthogonalOPA_apply] using max_eq_left hle
      have hgi_le : g i ≤ μ + lam j := by
        simpa using inv_anti₀ (inv_pos.mpr hμlam) (sub_nonpos.mp hle)
      have hη_eq : η i = μ + lam j - g i := by simp [η, fixedOrthogonalDualEta, j, hpi0]
      exact ⟨by linarith, by rw [hpi0, mul_zero]⟩
    · have hpi_eq : p i = (μ + lam j)⁻¹ - (g i)⁻¹ := by
        simpa [p, j, fixedOrthogonalOPA_apply] using max_eq_right hgt.le
      have h1 : 1 + g i * p i = g i / (μ + lam j) := by
        rw [hpi_eq]; field_simp [hμlam.ne', hgi.ne']; ring
      have hdiv : g i / (1 + g i * p i) = μ + lam j := by
        rw [h1]; field_simp [hμlam.ne', hgi.ne']
      have hη0 : η i = 0 := by dsimp [η, fixedOrthogonalDualEta, j]; linarith
      exact ⟨by linarith, by rw [hη0, zero_mul]⟩
  rw [isFixedOrthogonalKKT_iff]
  refine ⟨fun j i hi ↦ ?_, ⟨hcs_μ, hcs_lam, fun i ↦ (hη_prop i).2⟩,
    ⟨hμ, hlam, fun i ↦ (hη_prop i).1⟩, hp⟩
  dsimp [η, fixedOrthogonalDualEta, p]; rw [cfg.groupOf_eq_iff.mpr hi]; ring

private lemma kkt_pointwise_log_bound {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p q : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i)
    (hq : ∀ i : Fin m, 0 ≤ q i) (i : Fin m) :
    Real.log (1 + g i * q i) - Real.log (1 + g i * p i) ≤
      (μ + lam (cfg.groupOf i)) * (q i - p i) ∧
    (q i ≠ p i →
      Real.log (1 + g i * q i) - Real.log (1 + g i * p i) <
        (μ + lam (cfg.groupOf i)) * (q i - p i)) := by
  rw [isFixedOrthogonalKKT_iff] at hkkt
  have hgi : 0 < g i := hg i
  have hpi : 0 ≤ p i := (cfg.mem_feasiblePowerSet_iff.mp hkkt.2.2.2).1 i
  have hqi : 0 ≤ q i := hq i
  have ha : 0 < 1 + g i * q i := by positivity
  have hb : 0 < 1 + g i * p i := by positivity
  have hstat := hkkt.1 (cfg.groupOf i) i (cfg.mem_groups_groupOf i); rw [neg_div] at hstat
  have hcs_η : η i * p i = 0 := hkkt.2.1.2.2 i
  have hη_nn : 0 ≤ η i := hkkt.2.2.1.2.2 i
  have hslope_le : g i * (q i - p i) / (1 + g i * p i) ≤
      (μ + lam (cfg.groupOf i)) * (q i - p i) := by
    have hcoeff : g i / (1 + g i * p i) = μ + lam (cfg.groupOf i) - η i := by linarith
    have hrew : g i * (q i - p i) / (1 + g i * p i) =
        (g i / (1 + g i * p i)) * (q i - p i) := by ring
    rw [hrew, hcoeff]
    have hexp : (μ + lam (cfg.groupOf i) - η i) * (q i - p i) =
        (μ + lam (cfg.groupOf i)) * (q i - p i) - η i * q i + η i * p i := by ring
    rw [hexp, hcs_η, add_zero]; linarith [mul_nonneg hη_nn hqi]
  have hdiv_eq : (1 + g i * q i) / (1 + g i * p i) - 1 =
      g i * (q i - p i) / (1 + g i * p i) := by field_simp [hb.ne']; ring
  have hlog_le : Real.log (1 + g i * q i) - Real.log (1 + g i * p i) ≤
      g i * (q i - p i) / (1 + g i * p i) := by
    rw [← Real.log_div ha.ne' hb.ne', ← hdiv_eq]
    exact Real.log_le_sub_one_of_pos (div_pos ha hb)
  refine ⟨hlog_le.trans hslope_le, fun hne ↦ ?_⟩
  have hab_ne : (1 + g i * q i) / (1 + g i * p i) ≠ 1 := fun heq ↦
    hne (mul_left_cancel₀ hgi.ne' (by linarith [(div_eq_one_iff_eq hb.ne').mp heq]))
  have hlog_lt : Real.log (1 + g i * q i) - Real.log (1 + g i * p i) <
      g i * (q i - p i) / (1 + g i * p i) := by
    rw [← Real.log_div ha.ne' hb.ne', ← hdiv_eq]
    exact Real.log_lt_sub_one_of_pos (div_pos ha hb) hab_ne
  exact lt_of_lt_of_le hlog_lt hslope_le

private lemma kkt_dual_sum_nonpos {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p q : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hq : q ∈ cfg.feasiblePowerSet) :
    ∑ i : Fin m, (μ + lam (cfg.groupOf i)) * (q i - p i) ≤ 0 := by
  rw [isFixedOrthogonalKKT_iff] at hkkt
  rw [cfg.mem_feasiblePowerSet_iff] at hq
  have hsplit : (∑ i : Fin m, (μ + lam (cfg.groupOf i)) * (q i - p i)) =
      μ * ((∑ i : Fin m, q i) - cfg.totalPower) -
        μ * ((∑ i : Fin m, p i) - cfg.totalPower) +
        (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, q i) - cfg.groupPower j)) -
        (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j)) := by
    have h1 : (∑ i : Fin m, (μ + lam (cfg.groupOf i)) * (q i - p i)) =
        μ * ((∑ i : Fin m, q i) - ∑ i : Fin m, p i) +
          (∑ i : Fin m, lam (cfg.groupOf i) * q i -
            ∑ i : Fin m, lam (cfg.groupOf i) * p i) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, cfg.sum_groupOf_mul lam q, cfg.sum_groupOf_mul lam p]
    have h2 : (∑ j : Fin s, lam j * ∑ i ∈ cfg.groups j, q i) -
        (∑ j : Fin s, lam j * ∑ i ∈ cfg.groups j, p i) =
        (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, q i) - cfg.groupPower j)) -
          (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, p i) - cfg.groupPower j)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [h2]; ring
  rw [hsplit, hkkt.2.1.1, sub_zero, Finset.sum_eq_zero (fun j _ ↦ hkkt.2.1.2.1 j), sub_zero]
  have hμ_le : μ * ((∑ i : Fin m, q i) - cfg.totalPower) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hkkt.2.2.1.1 (sub_nonpos.mpr hq.2.1)
  have hlam_le : (∑ j : Fin s, lam j * ((∑ i ∈ cfg.groups j, q i) - cfg.groupPower j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hkkt.2.2.1.2.1 j) (sub_nonpos.mpr (hq.2.2 j))
  linarith

/-- Any power allocation $p$ satisfying `IsFixedOrthogonalKKT` with $g_i > 0$ is a global
maximizer of `fixedOrthogonalObj g` on $S_P$. -/
theorem isMaxOn_fixedOrthogonalObj_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i) :
    IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet p := by
  intro q hq
  change fixedOrthogonalObj g q ≤ fixedOrthogonalObj g p
  have hq' := cfg.mem_feasiblePowerSet_iff.mp hq
  have hdiff : fixedOrthogonalObj g q - fixedOrthogonalObj g p ≤
      ∑ i : Fin m, (μ + lam (cfg.groupOf i)) * (q i - p i) := by
    rw [fixedOrthogonalObj_def, fixedOrthogonalObj_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (kkt_pointwise_log_bound hkkt hg hq'.1 i).1
  linarith [kkt_dual_sum_nonpos hkkt hq]

/-- Uniqueness of the global maximizer of `fixedOrthogonalObj g` on $S_P$ under
`IsFixedOrthogonalKKT`. -/
theorem eq_of_isMaxOn_fixedOrthogonalObj {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p q : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i)
    (hq : q ∈ cfg.feasiblePowerSet) (hmax : IsMaxOn (fixedOrthogonalObj g) cfg.feasiblePowerSet q) :
    q = p := by
  by_contra hne
  have hex : ∃ i : Fin m, q i ≠ p i := by by_contra hno; push Not at hno; exact hne (funext hno)
  obtain ⟨i₀, hi₀⟩ := hex
  have hq' := cfg.mem_feasiblePowerSet_iff.mp hq
  have hlt : fixedOrthogonalObj g q - fixedOrthogonalObj g p <
      ∑ i : Fin m, (μ + lam (cfg.groupOf i)) * (q i - p i) := by
    rw [fixedOrthogonalObj_def, fixedOrthogonalObj_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_lt_sum
      (fun i _ ↦ (kkt_pointwise_log_bound hkkt hg hq'.1 i).1)
      ⟨i₀, Finset.mem_univ i₀, (kkt_pointwise_log_bound hkkt hg hq'.1 i₀).2 hi₀⟩
  have hge : fixedOrthogonalObj g p ≤ fixedOrthogonalObj g q :=
    hmax ((isFixedOrthogonalKKT_iff ..).mp hkkt).2.2.2
  linarith [kkt_dual_sum_nonpos hkkt hq]

/-- Optimal diagonal transmit covariance matrix $\mathbf{R}^* = \mathbf{D}(p_i^*)$. -/
noncomputable def fixedOrthogonalOptimalCov {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal (fun i ↦ (fixedOrthogonalOPA cfg g μ lam i : ℂ))

theorem fixedOrthogonalOptimalCov_def {m s : ℕ} (cfg : AntennaGroupPartition m s)
    (g : Fin m → ℝ) (μ : ℝ) (lam : Fin s → ℝ) :
    fixedOrthogonalOptimalCov cfg g μ lam =
      diagonal (fun i ↦ (fixedOrthogonalOPA cfg g μ lam i : ℂ)) := by rfl

/-- **Theorem 1** (Fixed Orthogonal MIMO Optimal Covariance and Capacity): under
`IsFixedOrthogonalKKT` with $g_i > 0$, $\mathbf{R}^* = \mathbf{D}(p_i^*)$ belongs to $S_R$,
maximizes $\mathbf{R} \mapsto \ln|\mathbf{I} + \mathbf{D}(g_i)\mathbf{R}|$ over $S_R$, and achieves
capacity $C^* = \sum_{i=1}^m \ln(1 + g_i p_i^*)$. -/
theorem isMaxOn_fixedMimoRate_diagonal_of_kkt {m s : ℕ} {cfg : AntennaGroupPartition m s}
    {g p : Fin m → ℝ} {μ : ℝ} {lam : Fin s → ℝ} {η : Fin m → ℝ}
    (hkkt : IsFixedOrthogonalKKT cfg g p μ lam η) (hg : ∀ i : Fin m, 0 < g i) :
    p = fixedOrthogonalOPA cfg g μ lam ∧
      diagonal (fun i ↦ (p i : ℂ)) ∈ cfg.feasibleCovSet ∧
      IsMaxOn (fixedMimoRate (diagonal (fun i ↦ (g i : ℂ)))) cfg.feasibleCovSet
        (diagonal (fun i ↦ (p i : ℂ))) ∧
      fixedMimoRate (diagonal (fun i ↦ (g i : ℂ))) (diagonal (fun i ↦ (p i : ℂ))) =
        ∑ i : Fin m, Real.log (1 + g i * p i) := by
  have hp_eq := eq_fixedOrthogonalOPA_of_kkt hkkt hg
  have hp_mem : p ∈ cfg.feasiblePowerSet := ((isFixedOrthogonalKKT_iff ..).mp hkkt).2.2.2
  have hR_mem : diagonal (fun i ↦ (p i : ℂ)) ∈ cfg.feasibleCovSet :=
    cfg.diagonal_mem_feasibleCovSet_iff.mpr hp_mem
  have hval := fixedMimoRate_diagonal_diagonal (fun i ↦ (hg i).le)
    (cfg.mem_feasiblePowerSet_iff.mp hp_mem).1
  have hp_max := isMaxOn_fixedOrthogonalObj_of_kkt hkkt hg
  refine ⟨hp_eq, hR_mem, fun R hR ↦ ?_, hval⟩
  change fixedMimoRate (diagonal (fun i ↦ (g i : ℂ))) R ≤
    fixedMimoRate (diagonal (fun i ↦ (g i : ℂ))) (diagonal (fun i ↦ (p i : ℂ)))
  rw [hval]
  exact (fixedMimoRate_diagonal_le_fixedOrthogonalObj (fun i ↦ (hg i).le)
    (cfg.mem_feasibleCovSet_iff.mp hR).1).trans
    (hp_max (cfg.diag_mem_feasiblePowerSet_of_mem_feasibleCovSet hR))

end Papers.arxiv_2305_01106
