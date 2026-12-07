module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanny Ramirez, Maaike Odijk, Dario
   Bauso, "Cascading failures: dynamics, stability and control", arXiv:2305.00838,
   https://arxiv.org/abs/2305.00838. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2305_00838.Defs

/-!
# Cascading Failures in Financial Networks: Positive-Systems and Stability Analysis

This module formalizes Section 3 (`\label{sec:analysis}`, lines 264–510) of Stefanny Ramirez,
Maaike Odijk, and Dario Bauso, *Cascading failures: dynamics, stability and control*
(`arXiv:2305.00838v2`), analyzing positive invariance, equilibrium existence/uniqueness, and
asymptotic stability of the orthant-transformed error dynamics:

1. **Offset vector nonnegativity (Lemma 1)**: sufficient conditions `(13)`–`(14)`
   for `0 ≤ offsetVec C D p vThreshold β r X` on an orthant `orthantSet r`, strict positivity on
   `negIndexSet r` under strict `(13)`, and boundary-safe nonnegativity on the closed nonnegative
   orthant when `(Dp)_i ≤ ((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i` on `negIndexSet r`.
2. **Matrix nonnegativity under decoupled cross-holdings (Lemma 2)**: entrywise nonnegativity of
`structureMatrix C r` under
   block-diagonal cross-holdings and entrywise nonnegativity of
   `submatrixPosRows C r` (with `submatrixPosNeg C r = 0`) when healthy companies hold no shares
   in failed companies.
3. **Positive invariance of the orthant and safe cone (Theorem 1)**: forward
   invariance of `orthantSet r` and `0 ≤ X(t)` under strict `(13)` on `negIndexSet r`, `(14)` on
   `posIndexSet r`, and `(15)`; boundary-safe forward invariance of `0 ≤ X(t)` when
   `(Dp)_i ≤ ((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i` on `negIndexSet r`; unconditional
   forward invariance of healthy components and `safeSubspace r` under `(14)`
   and `(16)`; and a concrete `Fin 1` counterexample at equality in `(13)` when `0 < β`.
4. **Equilibrium point and asymptotic stability (Theorem 2)**:
   `L∞` operator-norm contraction, invertibility of `1 - structureMatrix C r`, and Schur
   stability under the row-sum condition `(19)`, together with uniqueness of the equilibrium
   `X* = (1 - structureMatrix C r)⁻¹ *ᵥ offsetVec C D p vThreshold β r X*` and convergence
   `Tendsto X atTop (𝓝 X*)`.
5. **Healthy-component invariance under bounded failed states (Theorem 3)**:
   repaired sufficient condition including the diagonal factor `(externalShare C i.1)⁻¹` when
   `stateNeg r (X t)` remains in `inHyperbox r XBar`, plus a concrete
   `Fin 2` counterexample showing necessity of `(externalShare C i.1)⁻¹`.

## Main declarations

- **Offset nonnegativity (Lemma 1)**: `FinancialNetwork.offsetVec_nonneg_of_mem_orthantSet`,
  `FinancialNetwork.offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet`,
  `FinancialNetwork.offsetVec_pos_negIndexSet_of_strict`,
  `FinancialNetwork.offsetVec_nonneg_of_nonneg_of_le_threshold`.
- **Structure-matrix nonnegativity (Lemma 2)**:
  `FinancialNetwork.structureMatrix_isEntrywiseNonneg_of_blockDiagonal`,
  `FinancialNetwork.structureMatrix_isEntrywiseNonneg_iff`,
  `FinancialNetwork.submatrixPosRows_isEntrywiseNonneg_of_posNeg_zero`,
  `FinancialNetwork.submatrixPosNeg_eq_zero_of_posNeg_zero`.
- **Positive invariance (Theorem 1)**:
  `FinancialNetwork.orthantErrorTrajectory_mem_orthantSet_and_nonneg`,
  `FinancialNetwork.orthantErrorTrajectory_nonneg_of_le_threshold`,
  `FinancialNetwork.orthantErrorTrajectory_posIndexSet_nonneg`,
  `FinancialNetwork.errorTrajectory_mem_safeSubspace_of_posNeg_zero`,
  `FinancialNetwork.counterexample_thm1_boundary_recovery`.
- **Equilibrium and Schur stability (Theorem 2)**:
  `FinancialNetwork.structureMatrix_opNorm_lt_one_and_schurStable`,
  `FinancialNetwork.tendsto_orthantErrorTrajectory_equilibrium`,
  `FinancialNetwork.tendsto_orthantErrorTrajectory_equilibrium_of_invariant`.
- **Hyperbox healthy invariance (Theorem 3)**:
  `FinancialNetwork.orthantErrorTrajectory_posIndexSet_nonneg_of_inHyperbox`,
  `FinancialNetwork.counterexample_thm3_missing_inv_externalShare`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2305.00838v2`), Section 3:
  - Lemma 1 (`\label{trm:bk}`, lines
    277–329): `offsetVec_nonneg_of_mem_orthantSet`,
    `offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet`,
    `offsetVec_pos_negIndexSet_of_strict`, `offsetVec_nonneg_of_nonneg_of_le_threshold`.
  - Lemma 2 (`\label{trm:pos_analysis_case4}`, lines 336–348):
    `structureMatrix_isEntrywiseNonneg_of_blockDiagonal`,
    `structureMatrix_isEntrywiseNonneg_iff`,
    `submatrixPosRows_isEntrywiseNonneg_of_posNeg_zero`,
    `submatrixPosNeg_eq_zero_of_posNeg_zero`.
  - Theorem 1 (`\label{thm1}`, lines 355–384):
    `orthantErrorTrajectory_mem_orthantSet_and_nonneg`,
    `orthantErrorTrajectory_nonneg_of_le_threshold`,
    `orthantErrorTrajectory_posIndexSet_nonneg`,
    `errorTrajectory_mem_safeSubspace_of_posNeg_zero`,
    `counterexample_thm1_boundary_recovery`.
  - Theorem 2 (`\label{trm:analysis_equilirbium}`, lines 388–446):
    `structureMatrix_opNorm_lt_one_and_schurStable`,
    `tendsto_orthantErrorTrajectory_equilibrium`,
    `tendsto_orthantErrorTrajectory_equilibrium_of_invariant`.
  - Theorem 3 (`\label{thm33}`,
    lines 454–510): `orthantErrorTrajectory_posIndexSet_nonneg_of_inHyperbox`,
    `counterexample_thm3_missing_inv_externalShare`.

## Formalization Notes

- **Section 3, Theorem 1 (`\label{thm1}`, lines 355–381)**: At equality in condition
  `(\ref{constraintb>0_1})`, namely $(D p)_i = ((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i +
  \beta$ with $\beta > 0$ and $i \in \mathcal{N}^{(r)}$, a trajectory initialized at $x(0) \in
  \mathcal{O}^{(r)}$ ($X(0) > 0$) can reach the boundary $X_i(1) = 0$ ($x_i(1) = 0$), where the
  failure penalty switches off and drives $X_i(2) = -\hat{c}_{ii} \beta < 0$
  (`counterexample_thm1_boundary_recovery`). Replacing `(\ref{constraintb>0_1})` by strict
  inequality on $\mathcal{N}^{(r)}$ (`orthantErrorTrajectory_mem_orthantSet_and_nonneg`) or by
  $(D p)_i \le ((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i$ on $\mathcal{N}^{(r)}$
  (`orthantErrorTrajectory_nonneg_of_le_threshold`) guarantees $X(t) \ge 0$ for all $t \ge 0$,
  while `(\ref{pos_sub})` (`orthantErrorTrajectory_posIndexSet_nonneg`) holds unconditionally.
- **Section 3, Theorem 3 (`\label{thm33}`, line 457 vs line 491)**: Equation `(\ref{pos_sub1})` in
  the theorem statement omits the diagonal factor $\hat{C}^{-1}_{ii} = \hat{c}_{ii}^{-1}$ before
  $(A^{(r)}_- \bar{X}_-)_i$ that appears in the proof (`\label{eq:dpbr3}`, lines 486 and 491) and
  in Theorem 5 (`\label{eq:u1_pos}`, line 715). Omitting $\hat{c}_{ii}^{-1}$ makes the printed
  condition strictly too weak when $0 < \hat{c}_{ii} < 1$
  (`counterexample_thm3_missing_inv_externalShare`); restoring `(externalShare C i.1)⁻¹`
  recovers the theorem (`orthantErrorTrajectory_posIndexSet_nonneg_of_inHyperbox`).
-/

public section

open Filter Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2305_00838

namespace FinancialNetwork

/-! ### 1. Lemma 1: Nonnegativity of the orthant offset vector `b^{(r)}(X)` -/

/-- **Lemma 1, transformed-state form**: if `C` is a cross-holding matrix and
`signMatrix r *ᵥ X ∈ orthantSet r`, then conditions `(13)` on `negIndexSet r` and `(14)` on
`posIndexSet r` imply `0 ≤ offsetVec C D p vThreshold β r X`. -/
theorem offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {X : Fin n → ℝ} (hX : signMatrix r *ᵥ X ∈ orthantSet r)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i) :
    0 ≤ offsetVec C D p vThreshold β r X := by
  obtain ⟨hXpos, hXneg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp hX
  intro i
  by_cases hri : r i = true
  · have hi : i ∈ posIndexSet r := mem_posIndexSet.mpr hri
    rw [offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β hi (hXpos i hi)]
    exact mul_nonneg (hC.externalShare_nonneg i) (sub_nonneg.mpr (hpos i hi))
  · have hi : i ∈ negIndexSet r := mem_negIndexSet.mpr (Bool.eq_false_iff.mpr hri)
    rw [offsetVec_apply_of_mem_negIndexSet hC D p vThreshold β hi (hXneg i hi)]
    exact mul_nonneg (hC.externalShare_nonneg i) (sub_nonneg.mpr (hneg i hi))

/-- **Lemma 1, original-orthant form**: for `x ∈ orthantSet r` and
`X = signMatrix r *ᵥ x`, conditions `(13)` and `(14)` imply `0 ≤ offsetVec C D p vThreshold β r X`.
-/
theorem offsetVec_nonneg_of_mem_orthantSet {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {x : Fin n → ℝ} (hx : x ∈ orthantSet r)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i) :
    0 ≤ offsetVec C D p vThreshold β r (signMatrix r *ᵥ x) := by
  refine offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet hC D p vThreshold β ?_ hneg hpos
  rwa [signMatrix_mulVec_signMatrix_mulVec]

/-- Under strict `(13)` on `negIndexSet r` and `signMatrix r *ᵥ X ∈ orthantSet r`, every failed
coordinate `i ∈ negIndexSet r` satisfies `0 < offsetVec C D p vThreshold β r X i`. -/
theorem offsetVec_pos_negIndexSet_of_strict {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {X : Fin n → ℝ} (hX : signMatrix r *ᵥ X ∈ orthantSet r)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i < (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β) :
    ∀ i ∈ negIndexSet r, 0 < offsetVec C D p vThreshold β r X i := by
  obtain ⟨-, hXneg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp hX
  intro i hi
  rw [offsetVec_apply_of_mem_negIndexSet hC D p vThreshold β hi (hXneg i hi)]
  exact mul_pos (hC.externalShare_pos i) (sub_pos.mpr (hneg i hi))

/-- Boundary-safe nonnegativity of `offsetVec` on the closed nonnegative orthant `0 ≤ X`: if
`0 ≤ β`, `(D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i` for
`i ∈ negIndexSet r`, and `(14)` holds for `i ∈ posIndexSet r`, then
`0 ≤ offsetVec C D p vThreshold β r X` even when `X i = 0` for `i ∈ negIndexSet r`. -/
theorem offsetVec_nonneg_of_nonneg_of_le_threshold {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) {r : Orthant n} {X : Fin n → ℝ} (hX : 0 ≤ X)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i) :
    0 ≤ offsetVec C D p vThreshold β r X := by
  intro i
  by_cases hri : r i = true
  · have hi : i ∈ posIndexSet r := mem_posIndexSet.mpr hri
    rw [offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β hi (hX i)]
    exact mul_nonneg (hC.externalShare_nonneg i) (sub_nonneg.mpr (hpos i hi))
  · have hi : i ∈ negIndexSet r := mem_negIndexSet.mpr (Bool.eq_false_iff.mpr hri)
    rcases eq_or_lt_of_le (hX i) with hzero | hlt
    · rw [offsetVec_apply_zero_of_mem_negIndexSet hC D p vThreshold β hi hzero.symm]
      exact mul_nonneg (hC.externalShare_nonneg i) (sub_nonneg.mpr (hneg i hi))
    · rw [offsetVec_apply_of_mem_negIndexSet hC D p vThreshold β hi hlt]
      exact mul_nonneg (hC.externalShare_nonneg i) (by linarith [hneg i hi])

/-! ### 2. Lemma 2: Entrywise nonnegativity of `A^{(r)}` and `\hat{A}^{(r)}` -/

/-- **Lemma 2 (`\label{trm:pos_analysis_case4}`, first part `\label{cil}`)**: if `C` is a
cross-holding matrix and `C i l = 0` whenever `signDiag r i ≠ signDiag r l`, then
`structureMatrix C r` is entrywise nonnegative. -/
theorem structureMatrix_isEntrywiseNonneg_of_blockDiagonal {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) {r : Orthant n}
    (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0) :
    (structureMatrix C r).IsEntrywiseNonneg := by
  intro i l
  rw [structureMatrix_apply hC]
  by_cases hs : signDiag r i = signDiag r l
  · have hmul_eq :
        signDiag r i * externalShare C i * C i l * (externalShare C l)⁻¹ * signDiag r l =
          (signDiag r l * signDiag r l) *
            (externalShare C i * C i l * (externalShare C l)⁻¹) := by
      rw [hs]; ring
    rw [hmul_eq, signDiag_mul_self, one_mul]
    exact mul_nonneg (mul_nonneg (hC.externalShare_nonneg i) (hC.entry_nonneg i l))
      (inv_nonneg.mpr (hC.externalShare_nonneg l))
  · rw [hcil i l hs]
    simp

/-- Exact equivalence for Lemma 2: for a valid cross-holding matrix `C`,
`(structureMatrix C r).IsEntrywiseNonneg` holds if and only if `C i l = 0` whenever
`signDiag r i ≠ signDiag r l`. -/
theorem structureMatrix_isEntrywiseNonneg_iff {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (r : Orthant n) :
    (structureMatrix C r).IsEntrywiseNonneg ↔
      ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0 := by
  refine ⟨fun hnonneg i l hs ↦ ?_, structureMatrix_isEntrywiseNonneg_of_blockDiagonal hC⟩
  have hentry := hnonneg i l
  rw [structureMatrix_apply hC] at hentry
  have hprod : signDiag r i * signDiag r l = -1 := by
    cases hri : r i <;> cases hrl : r l <;> simp_all [signDiag_def]
  have hrewrite :
      signDiag r i * externalShare C i * C i l * (externalShare C l)⁻¹ * signDiag r l =
        -(externalShare C i * C i l * (externalShare C l)⁻¹) := by
    calc signDiag r i * externalShare C i * C i l * (externalShare C l)⁻¹ * signDiag r l
        = (signDiag r i * signDiag r l) *
            (externalShare C i * C i l * (externalShare C l)⁻¹) := by ring
      _ = -(externalShare C i * C i l * (externalShare C l)⁻¹) := by rw [hprod, neg_one_mul]
  rw [hrewrite, neg_nonneg] at hentry
  have hpos_factor : 0 < externalShare C i * (externalShare C l)⁻¹ :=
    mul_pos (hC.externalShare_pos i) (inv_pos.mpr (hC.externalShare_pos l))
  have hmul_le : externalShare C i * (externalShare C l)⁻¹ * C i l ≤ 0 := by linarith
  have hle_zero : C i l ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hpos_factor
  exact le_antisymm hle_zero (hC.entry_nonneg i l)

/-- Under condition `(16)` (`\label{cilsub}`, `C i l = 0` for `i ∈ posIndexSet r` and
`l ∈ negIndexSet r`), the healthy-to-failed coupling block `submatrixPosNeg C r` vanishes. -/
theorem submatrixPosNeg_eq_zero_of_posNeg_zero {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) {r : Orthant n}
    (hcilsub : ∀ i ∈ posIndexSet r, ∀ l ∈ negIndexSet r, C i l = 0) :
    submatrixPosNeg C r = 0 := by
  ext i l
  rw [submatrixPosNeg_apply, structureMatrix_apply hC, hcilsub i.1 i.2 l.1 l.2]
  simp

/-- **Lemma 2 (`\label{trm:pos_analysis_case4}`, second part `\label{cilsub}`)**: if `C` is a
cross-holding matrix and `C i l = 0` for all `i ∈ posIndexSet r` and `l ∈ negIndexSet r`, then
the healthy-row submatrix `submatrixPosRows C r` is entrywise nonnegative. -/
theorem submatrixPosRows_isEntrywiseNonneg_of_posNeg_zero {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) {r : Orthant n}
    (hcilsub : ∀ i ∈ posIndexSet r, ∀ l ∈ negIndexSet r, C i l = 0) :
    (submatrixPosRows C r).IsEntrywiseNonneg := by
  intro i l
  rw [submatrixPosRows_apply]
  by_cases hl : l ∈ posIndexSet r
  · exact submatrixPosPos_isEntrywiseNonneg hC r i ⟨l, hl⟩
  · have hl_neg : l ∈ negIndexSet r := notMem_posIndexSet_iff.mp hl
    have hzero := congrFun (congrFun (submatrixPosNeg_eq_zero_of_posNeg_zero hC hcilsub) i)
      ⟨l, hl_neg⟩
    simp only [submatrixPosNeg_apply, Matrix.zero_apply] at hzero
    exact le_of_eq hzero.symm

/-! ### 3. Theorem 1: Positive invariance of the orthant and safe cone -/

/-- **Theorem 1 (`\label{thm1}`, first part `\label{pos}`)**: under strict `(13)` on
`negIndexSet r`, `(14)` on `posIndexSet r`, and `(15)`, any trajectory starting
at `x₀ ∈ orthantSet r` (`X₀ = signMatrix r *ᵥ x₀`) remains inside `orthantSet r` with `0 ≤ X(t)`
for all `t : ℕ`. -/
theorem orthantErrorTrajectory_mem_orthantSet_and_nonneg {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ orthantSet r)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i < (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0) (t : ℕ) :
    let X := orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀)
    signMatrix r *ᵥ X t ∈ orthantSet r ∧ 0 ≤ X t := by
  intro X
  have hA : (structureMatrix C r).IsEntrywiseNonneg :=
    structureMatrix_isEntrywiseNonneg_of_blockDiagonal hC hcil
  have hmem : ∀ k : ℕ, signMatrix r *ᵥ X k ∈ orthantSet r := by
    intro k
    induction k with
    | zero =>
      dsimp only [X]
      rw [orthantErrorTrajectory_zero, signMatrix_mulVec_signMatrix_mulVec]
      exact hx₀
    | succ k ih =>
      obtain ⟨hk_pos, hk_neg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp ih
      have hk_nonneg : ∀ j, 0 ≤ X k j := by
        intro j
        by_cases hj : j ∈ posIndexSet r
        · exact hk_pos j hj
        · exact (hk_neg j (notMem_posIndexSet_iff.mp hj)).le
      have hb_nonneg := offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet hC D p vThreshold β ih
        (fun i hi ↦ (hneg i hi).le) hpos
      have hb_pos := offsetVec_pos_negIndexSet_of_strict hC D p vThreshold β ih hneg
      have hsucc : X (k + 1) = structureMatrix C r *ᵥ X k + offsetVec C D p vThreshold β r (X k) :=
        rfl
      refine signMatrix_mulVec_mem_orthantSet_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hsucc, Pi.add_apply]
        exact add_nonneg (hA.mulVec_nonneg hk_nonneg i) (hb_nonneg i)
      · rw [hsucc, Pi.add_apply]
        exact add_pos_of_nonneg_of_pos (hA.mulVec_nonneg hk_nonneg i) (hb_pos i hi)
  have hXt := hmem t
  obtain ⟨ht_pos, ht_neg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp hXt
  refine ⟨hXt, fun j ↦ ?_⟩
  by_cases hj : j ∈ posIndexSet r
  · exact ht_pos j hj
  · exact (ht_neg j (notMem_posIndexSet_iff.mp hj)).le

/-- Boundary-safe positive invariance on the closed nonnegative orthant `0 ≤ X₀`:
if `0 ≤ β`, `(D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i` for
`i ∈ negIndexSet r`, `(14)` holds for `i ∈ posIndexSet r`, and `(15)` holds, then
`0 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t` for all `t : ℕ`. -/
theorem orthantErrorTrajectory_nonneg_of_le_threshold {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) {r : Orthant n} {X₀ : Fin n → ℝ} (hX₀ : 0 ≤ X₀)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0) (t : ℕ) :
    0 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t := by
  have hA : (structureMatrix C r).IsEntrywiseNonneg :=
    structureMatrix_isEntrywiseNonneg_of_blockDiagonal hC hcil
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    intro i
    rw [orthantErrorTrajectory_succ, orthantErrorStep_apply]
    exact add_nonneg (hA.mulVec_nonneg ih i)
      (offsetVec_nonneg_of_nonneg_of_le_threshold hC D p vThreshold hβ ih hneg hpos i)

/-- **Counterexample to non-strict `(13)` at equality when `0 < β`**: on a single-company
network (`n = 1, m = 1`) with `C = 0`, `vThreshold = 0`, `β = 2`, `p = 1`, `D = 1`, failed orthant
`r = ![false]`, and initial state `x₀ = ![-1] ∈ orthantSet r` (`X₀ = ![1] > 0`), equality holds in
`(13)` (`1 + 1 = 2`), yet `X 1 0 = 0` and `X 2 0 = -2 < 0`. -/
theorem counterexample_thm1_boundary_recovery :
    ∃ (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (p : Fin 1 → ℝ)
      (vThreshold : Fin 1 → ℝ) (β : ℝ) (r : Orthant 1) (x₀ : Fin 1 → ℝ),
      IsCrossHoldingMatrix C ∧ 0 < β ∧ x₀ ∈ orthantSet r ∧
      (∀ i ∈ negIndexSet r,
        (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β) ∧
      (∀ i ∈ posIndexSet r,
        (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i) ∧
      (∀ i l : Fin 1, signDiag r i ≠ signDiag r l → C i l = 0) ∧
      orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 1 0 = 0 ∧
      orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 2 0 < 0 := by
  let C : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let p : Fin 1 → ℝ := fun _ ↦ 2
  let vThreshold : Fin 1 → ℝ := 0
  let β : ℝ := 2
  let r : Orthant 1 := fun _ ↦ false
  let x₀ : Fin 1 → ℝ := fun _ ↦ -1
  have hC : IsCrossHoldingMatrix C := isCrossHoldingMatrix_zero 1
  have hx₀ : x₀ ∈ orthantSet r := by
    simp [orthantSet_def, posIndexSet_def, negIndexSet_def, r, x₀]
  have hX₀ : (signMatrix r *ᵥ x₀) 0 = 1 := by
    simp [signMatrix_mulVec_apply, signDiag_def, r, x₀]
  have hb0 : offsetVec C D p vThreshold β r (signMatrix r *ᵥ x₀) 0 = 0 := by
    have hpos0 : 0 < (signMatrix r *ᵥ x₀) 0 := by linarith [hX₀]
    rw [offsetVec_apply_of_mem_negIndexSet hC D p vThreshold β (by simp [r]) hpos0]
    norm_num [C, D, p, vThreshold, β]
  have hX1 : orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 1 0 = 0 := by
    rw [orthantErrorTrajectory_succ, orthantErrorTrajectory_zero, orthantErrorStep_apply, hb0]
    simp [Matrix.mulVec, dotProduct, structureMatrix_diag_eq_zero hC r (0 : Fin 1)]
  have hX1_vec : orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 1 = 0 := by
    ext i; fin_cases i; exact hX1
  have hb1 : offsetVec C D p vThreshold β r 0 0 = -2 := by
    rw [offsetVec_apply_zero_of_mem_negIndexSet hC D p vThreshold β (by simp [negIndexSet_def, r])
      rfl]
    norm_num [C, D, p, vThreshold, β]
  have hX2 : orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 2 0 = -2 := by
    change orthantErrorStep C D p vThreshold β r
      (orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) 1) 0 = -2
    rw [hX1_vec, orthantErrorStep_apply, hb1]
    simp [Matrix.mulVec_zero]
  refine ⟨C, D, p, vThreshold, β, r, x₀, hC, by norm_num [β], hx₀, ?_, ?_, ?_, hX1, ?_⟩
  · intro i _; fin_cases i; norm_num [C, D, p, vThreshold, β]
  · intro i hi; simp [posIndexSet_def, r] at hi
  · intro i l hs; fin_cases i; fin_cases l; exact False.elim (hs rfl)
  · linarith [hX2]

/-- **Theorem 1 (`\label{thm1}`, second part `\label{pos_sub}`)**: unconditionally under `(14)` on
`posIndexSet r` and `(16)` (`\label{cilsub}`, `C i l = 0` for `i ∈ posIndexSet r` and
`l ∈ negIndexSet r`), healthy state coordinates remain nonnegative for all `t : ℕ`. -/
theorem orthantErrorTrajectory_posIndexSet_nonneg {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {X₀ : Fin n → ℝ}
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcilsub : ∀ i ∈ posIndexSet r, ∀ l ∈ negIndexSet r, C i l = 0)
    (hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ X₀ i) (t : ℕ) :
    ∀ i ∈ posIndexSet r, 0 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t i := by
  have hA_neg : submatrixPosNeg C r = 0 := submatrixPosNeg_eq_zero_of_posNeg_zero hC hcilsub
  have hA_pos : (submatrixPosPos C r).IsEntrywiseNonneg := submatrixPosPos_isEntrywiseNonneg hC r
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    intro i hi
    let iPos : {k // k ∈ posIndexSet r} := ⟨i, hi⟩
    let Xt := orthantErrorTrajectory C D p vThreshold β r X₀ t
    have hstep := congr_fun (statePos_orthantErrorStep_eq C D p vThreshold β r Xt) iPos
    simp only [statePos_apply, Pi.add_apply, offsetVecPos_apply] at hstep
    rw [orthantErrorTrajectory_succ]
    change 0 ≤ orthantErrorStep C D p vThreshold β r Xt iPos.1
    rw [hstep, hA_neg, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
      offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β hi (ih i hi)]
    exact add_nonneg (hA_pos.mulVec_nonneg (fun j ↦ ih j.1 j.2) iPos)
      (mul_nonneg (hC.externalShare_nonneg i) (sub_nonneg.mpr (hpos i hi)))

/-- Safe-cone invariance (`\mathcal{S}^{(r)}` in Theorem 1): under `(14)` and `(16)`, if
`x₀ ∈ safeSubspace r`, then `errorTrajectory C D p vThreshold β x₀ t ∈ safeSubspace r` for all
`t : ℕ`. -/
theorem errorTrajectory_mem_safeSubspace_of_posNeg_zero {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ safeSubspace r)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcilsub : ∀ i ∈ posIndexSet r, ∀ l ∈ negIndexSet r, C i l = 0) (t : ℕ) :
    errorTrajectory C D p vThreshold β x₀ t ∈ safeSubspace r := by
  have hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ (signMatrix r *ᵥ x₀) i := by
    intro i hi
    rw [signMatrix_mulVec_apply, signDiag_eq_one_of_mem_posIndexSet hi, one_mul]
    exact hx₀ i hi
  have hXt := orthantErrorTrajectory_posIndexSet_nonneg hC D p vThreshold β hpos hcilsub hX₀ t
  intro i hi
  have hconj := congr_fun (orthantErrorTrajectory_signMatrix_mulVec C D p vThreshold β r x₀ t) i
  rw [signMatrix_mulVec_apply, signDiag_eq_one_of_mem_posIndexSet hi, one_mul] at hconj
  rw [← hconj]
  exact hXt i hi

/-! ### 4. Theorem 2: Unique equilibrium and asymptotic Schur stability -/

/-- **Row-sum contraction and Schur stability**: for a cross-holding
matrix `C`, if `0 ≤ ∑_{l ≠ i} \hat{c}_{ii} c_{il} \hat{c}_{ll}⁻¹ < 1` for every `i : Fin n`,
then `structureMatrix C r` has `L∞` operator norm `< 1`, `1 - structureMatrix C r` is invertible,
and `structureMatrix C r` is Schur stable. -/
theorem structureMatrix_opNorm_lt_one_and_schurStable {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (r : Orthant n)
    (hsuff : ∀ i : Fin n,
      ∑ l ∈ Finset.univ.erase i,
        externalShare C i * C i l * (externalShare C l)⁻¹ < 1) :
    (open scoped Matrix.Norms.Operator in ‖structureMatrix C r‖) < 1 ∧
      IsUnit (1 - structureMatrix C r) ∧
      (structureMatrix C r).IsSchurStable := by
  open scoped Matrix.Norms.Operator in
  let A := structureMatrix C r
  have hnorm : ‖A‖ < 1 := by
    by_cases hne : Nonempty (Fin n)
    · rw [Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin n)).sup fun i : Fin n ↦ ∑ l : Fin n, ‖A i l‖₊) <
          (1 : ℝ≥0) := by
        rw [Finset.sup_lt_iff (a := (1 : ℝ≥0)) (zero_lt_one (α := ℝ≥0))]
        intro i _
        rw [← NNReal.coe_lt_coe, NNReal.coe_one, NNReal.coe_sum]
        have hsum_eq : (∑ l : Fin n, (‖A i l‖₊ : ℝ)) =
            ∑ l ∈ Finset.univ.erase i, externalShare C i * C i l * (externalShare C l)⁻¹ := by
          rw [← Finset.add_sum_erase Finset.univ (fun l ↦ (‖A i l‖₊ : ℝ)) (Finset.mem_univ i)]
          have hdiag : (‖A i i‖₊ : ℝ) = 0 := by
            dsimp only [A]
            rw [coe_nnNorm, Real.norm_eq_abs, structureMatrix_diag_eq_zero hC r i, abs_zero]
          rw [hdiag, zero_add]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [coe_nnNorm, Real.norm_eq_abs]
          exact abs_structureMatrix_apply hC r i l
        rw [hsum_eq]
        exact hsuff i
      exact_mod_cast hsup
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
      have h0 : A = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact zero_lt_one
  refine ⟨hnorm, Matrix.isUnit_one_sub_of_norm_lt_one hnorm, ?_⟩
  rw [Matrix.isSchurStable_iff]
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ (‖A‖ ^ k) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hnorm).mul_const
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun k ↦ by rw [sub_zero]; exact norm_nonneg (A ^ k))
      (fun k ↦ by
        rw [sub_zero]
        cases k with
        | zero => simp
        | succ k =>
          calc ‖A ^ (k + 1)‖ = ‖A ^ (k + 1) * 1‖ := by rw [mul_one]
            _ ≤ ‖A ^ (k + 1)‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_mul_le _ _
            _ ≤ ‖A‖ ^ (k + 1) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
                mul_le_mul_of_nonneg_right (norm_pow_le' A k.succ_pos) (norm_nonneg _))
      hpow_tendsto

private lemma inv_one_sub_mulVec_fixed_and_tendsto {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hunit : IsUnit (1 - A)) (hschur : A.IsSchurStable)
    (b X₀ : Fin n → ℝ) :
    let XStar := (1 - A)⁻¹ *ᵥ b
    A *ᵥ XStar + b = XStar ∧
      Tendsto (fun t : ℕ ↦ Nat.iterate (fun v ↦ A *ᵥ v + b) t X₀) atTop (𝓝 XStar) := by
  intro XStar
  have hmul_inv : (1 - A) * (1 - A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hfixed_sub : (1 - A) *ᵥ XStar = b := by
    dsimp only [XStar]
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hfixed : A *ᵥ XStar + b = XStar := by
    have hsub : XStar - A *ᵥ XStar = b := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hfixed_sub
    ext i
    have hi := congr_fun hsub i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  let X : ℕ → (Fin n → ℝ) := fun t ↦ Nat.iterate (fun v ↦ A *ᵥ v + b) t X₀
  have herr : ∀ t : ℕ, X t - XStar = (A ^ t) *ᵥ (X₀ - XStar) := by
    intro t
    induction t with
    | zero => simp [X]
    | succ t ih =>
      have hsucc : X (t + 1) = A *ᵥ X t + b := Function.iterate_succ_apply' _ t X₀
      have hdiff : X (t + 1) - XStar = A *ᵥ (X t - XStar) := by
        calc X (t + 1) - XStar = (A *ᵥ X t + b) - (A *ᵥ XStar + b) :=
              congrArg₂ (· - ·) hsucc hfixed.symm
          _ = A *ᵥ X t - A *ᵥ XStar := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
          _ = A *ᵥ (X t - XStar) := (Matrix.mulVec_sub A (X t) XStar).symm
      rw [hdiff, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hpow_zero : Tendsto (fun t : ℕ ↦ (A ^ t) *ᵥ (X₀ - XStar)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ (X₀ - XStar)) :=
      continuous_id.matrix_mulVec continuous_const
    have hcomp := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hschur)
    simpa [Function.comp_def] using hcomp
  have htendsto : Tendsto X atTop (𝓝 XStar) := by
    have hadd : Tendsto (fun t : ℕ ↦ (A ^ t) *ᵥ (X₀ - XStar) + XStar) atTop (𝓝 (0 + XStar)) :=
      hpow_zero.add tendsto_const_nhds
    rw [zero_add] at hadd
    exact hadd.congr fun t ↦ by rw [← herr t, sub_add_cancel]
  exact ⟨hfixed, htendsto⟩

/-- **Theorem 2, orthant-invariant form**: under `(13)`–`(14)`,
`(15)`, and the row-sum contraction condition `(19)`, if `signMatrix r *ᵥ X(t) ∈ orthantSet r` for
all `t : ℕ`, then `X(t)` converges to `X* = (1 - structureMatrix C r)⁻¹ *ᵥ offsetVec ... X₀ ≥ 0`.
-/
theorem tendsto_orthantErrorTrajectory_equilibrium_of_invariant {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {X₀ : Fin n → ℝ}
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i ≤ (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0)
    (hsuff : ∀ i : Fin n,
      ∑ l ∈ Finset.univ.erase i,
        externalShare C i * C i l * (externalShare C l)⁻¹ < 1)
    (hinv : ∀ t : ℕ,
      signMatrix r *ᵥ orthantErrorTrajectory C D p vThreshold β r X₀ t ∈ orthantSet r) :
    let A := structureMatrix C r
    let bStar := offsetVec C D p vThreshold β r X₀
    let XStar := (1 - A)⁻¹ *ᵥ bStar
    0 ≤ XStar ∧
      A *ᵥ XStar + bStar = XStar ∧
      Tendsto (orthantErrorTrajectory C D p vThreshold β r X₀) atTop (𝓝 XStar) := by
  intro A bStar XStar
  obtain ⟨-, hunit, hschur⟩ := structureMatrix_opNorm_lt_one_and_schurStable hC r hsuff
  obtain ⟨hfixed, htendsto_iter⟩ :=
    inv_one_sub_mulVec_fixed_and_tendsto hunit hschur bStar X₀
  have htraj_eq : ∀ t : ℕ,
      orthantErrorTrajectory C D p vThreshold β r X₀ t =
        Nat.iterate (fun v ↦ A *ᵥ v + bStar) t X₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [orthantErrorTrajectory_succ, Function.iterate_succ_apply', ← ih, orthantErrorStep_def]
      congr 1
      exact offsetVec_eq_of_signMatrix_mulVec_mem_orthantSet C D p vThreshold β (hinv t) (hinv 0)
  have htendsto : Tendsto (orthantErrorTrajectory C D p vThreshold β r X₀) atTop (𝓝 XStar) :=
    htendsto_iter.congr fun t ↦ (htraj_eq t).symm
  have hX₀_nonneg : 0 ≤ X₀ := by
    obtain ⟨h0_pos, h0_neg⟩ := signMatrix_mulVec_mem_orthantSet_iff.mp (hinv 0)
    intro j
    by_cases hj : j ∈ posIndexSet r
    · exact h0_pos j hj
    · exact (h0_neg j (notMem_posIndexSet_iff.mp hj)).le
  have hb_nonneg : 0 ≤ bStar :=
    offsetVec_nonneg_of_signMatrix_mulVec_mem_orthantSet hC D p vThreshold β (hinv 0) hneg hpos
  have htraj_nonneg :=
    orthantErrorTrajectory_nonneg_of_le_threshold_aux hC D p vThreshold β hcil hinv hb_nonneg
      hX₀_nonneg
  have hXStar_nonneg : 0 ≤ XStar := by
    intro i
    have hlim_i : Tendsto (fun t : ℕ ↦ orthantErrorTrajectory C D p vThreshold β r X₀ t i)
        atTop (𝓝 (XStar i)) := (tendsto_pi_nhds.mp htendsto) i
    exact ge_of_tendsto hlim_i (Eventually.of_forall fun t ↦ htraj_nonneg t i)
  exact ⟨hXStar_nonneg, hfixed, htendsto⟩
where
  orthantErrorTrajectory_nonneg_of_le_threshold_aux {n m : ℕ}
      {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
      (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
      {r : Orthant n} {X₀ : Fin n → ℝ}
      (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0)
      (hinv : ∀ t : ℕ,
        signMatrix r *ᵥ orthantErrorTrajectory C D p vThreshold β r X₀ t ∈ orthantSet r)
      (hb : 0 ≤ offsetVec C D p vThreshold β r X₀) (hX₀ : 0 ≤ X₀) (t : ℕ) :
      0 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t := by
    have hA := structureMatrix_isEntrywiseNonneg_of_blockDiagonal hC hcil
    induction t with
    | zero => exact hX₀
    | succ t ih =>
      intro i
      rw [orthantErrorTrajectory_succ, orthantErrorStep_apply,
        offsetVec_eq_of_signMatrix_mulVec_mem_orthantSet C D p vThreshold β (hinv t) (hinv 0)]
      exact add_nonneg (hA.mulVec_nonneg ih i) (hb i)

/-- **Theorem 2**: under strict
`(13)` on `negIndexSet r`, `(14)` on `posIndexSet r`, `(15)`, and the row-sum
stability bound `(19)`, for any initial state `x₀ ∈ orthantSet r`
(`X₀ = signMatrix r *ᵥ x₀`):
1. `X* = (1 - structureMatrix C r)⁻¹ *ᵥ offsetVec C D p vThreshold β r X₀` satisfies
   `signMatrix r *ᵥ X* ∈ orthantSet r` and `0 ≤ X*`;
2. `X*` satisfies the nonlinear equilibrium equation
   `X* = (1 - structureMatrix C r)⁻¹ *ᵥ offsetVec C D p vThreshold β r X*`;
3. `X*` is the unique equilibrium of `orthantErrorStep` in `{Y | signMatrix r *ᵥ Y ∈ orthantSet r}`;
4. `orthantErrorTrajectory C D p vThreshold β r X₀ t` converges to `X*` as `t → ∞`. -/
theorem tendsto_orthantErrorTrajectory_equilibrium {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ orthantSet r)
    (hneg : ∀ i ∈ negIndexSet r,
      (D *ᵥ p) i < (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β)
    (hpos : ∀ i ∈ posIndexSet r,
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i ≤ (D *ᵥ p) i)
    (hcil : ∀ i l : Fin n, signDiag r i ≠ signDiag r l → C i l = 0)
    (hsuff : ∀ i : Fin n,
      ∑ l ∈ Finset.univ.erase i,
        externalShare C i * C i l * (externalShare C l)⁻¹ < 1) :
    let X₀ := signMatrix r *ᵥ x₀
    let A := structureMatrix C r
    let XStar := (1 - A)⁻¹ *ᵥ offsetVec C D p vThreshold β r X₀
    signMatrix r *ᵥ XStar ∈ orthantSet r ∧
      0 ≤ XStar ∧
      XStar = (1 - A)⁻¹ *ᵥ offsetVec C D p vThreshold β r XStar ∧
      (∀ Y : Fin n → ℝ, signMatrix r *ᵥ Y ∈ orthantSet r →
        orthantErrorStep C D p vThreshold β r Y = Y → Y = XStar) ∧
      Tendsto (orthantErrorTrajectory C D p vThreshold β r X₀) atTop (𝓝 XStar) := by
  intro X₀ A XStar
  have hinv : ∀ t : ℕ,
      signMatrix r *ᵥ orthantErrorTrajectory C D p vThreshold β r X₀ t ∈ orthantSet r :=
    fun t ↦ (orthantErrorTrajectory_mem_orthantSet_and_nonneg hC D p vThreshold β hx₀ hneg hpos
      hcil t).1
  obtain ⟨hXStar_nonneg, hfixed, htendsto⟩ :=
    tendsto_orthantErrorTrajectory_equilibrium_of_invariant hC D p vThreshold β
      (fun i hi ↦ (hneg i hi).le) hpos hcil hsuff hinv
  have hA : A.IsEntrywiseNonneg := structureMatrix_isEntrywiseNonneg_of_blockDiagonal hC hcil
  have hb_pos : ∀ i ∈ negIndexSet r, 0 < offsetVec C D p vThreshold β r X₀ i :=
    offsetVec_pos_negIndexSet_of_strict hC D p vThreshold β (hinv 0) hneg
  have hXStar_mem : signMatrix r *ᵥ XStar ∈ orthantSet r := by
    refine signMatrix_mulVec_mem_orthantSet_iff.mpr
      ⟨fun i _ ↦ hXStar_nonneg i, fun i hi ↦ ?_⟩
    have hfix_i := congr_fun hfixed i
    simp only [Pi.add_apply] at hfix_i
    change 0 < ((1 - structureMatrix C r)⁻¹ *ᵥ offsetVec C D p vThreshold β r X₀) i
    rw [← hfix_i]
    exact add_pos_of_nonneg_of_pos (hA.mulVec_nonneg hXStar_nonneg i) (hb_pos i hi)
  have hb_eq : offsetVec C D p vThreshold β r XStar = offsetVec C D p vThreshold β r X₀ :=
    offsetVec_eq_of_signMatrix_mulVec_mem_orthantSet C D p vThreshold β hXStar_mem (hinv 0)
  have hself : XStar = (1 - A)⁻¹ *ᵥ offsetVec C D p vThreshold β r XStar := by
    rw [hb_eq]
  obtain ⟨-, hunit, -⟩ := structureMatrix_opNorm_lt_one_and_schurStable hC r hsuff
  have huniq : ∀ Y : Fin n → ℝ, signMatrix r *ᵥ Y ∈ orthantSet r →
      orthantErrorStep C D p vThreshold β r Y = Y → Y = XStar := by
    intro Y hY hfixY
    have hbY : offsetVec C D p vThreshold β r Y = offsetVec C D p vThreshold β r X₀ :=
      offsetVec_eq_of_signMatrix_mulVec_mem_orthantSet C D p vThreshold β hY (hinv 0)
    have hsub : (1 - A) *ᵥ Y = offsetVec C D p vThreshold β r X₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congr_fun hfixY i
      rw [orthantErrorStep_apply, hbY] at hi
      simp only [Pi.sub_apply]
      linarith
    have hmul := congrArg ((1 - A)⁻¹ *ᵥ ·) hsub
    have hinv_mul : (1 - A)⁻¹ * (1 - A) = 1 :=
      Matrix.nonsing_inv_mul (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec] at hmul
    exact hmul
  exact ⟨hXStar_mem, hXStar_nonneg, hself, huniq, htendsto⟩

/-! ### 5. Theorem 3: Healthy-component invariance under bounded failed states -/

/-- **Theorem 3 (`\label{thm33}`, repaired `\label{eq:dpbr3}`)**: assuming `stateNeg r (X t)`
remains in `inHyperbox r XBar` for all `t : ℕ`, if for every healthy index `i ∈ posIndexSet r`
$$(D p)_i \ge \bigl((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v}\bigr)_i
  - \hat{c}_{ii}^{-1} (A^{(r)}_- \bar{X}_-)_i,$$
then `∀ i ∈ posIndexSet r, 0 ≤ X₀ i` implies `∀ t : ℕ, ∀ i ∈ posIndexSet r, 0 ≤ X t i`. -/
theorem orthantErrorTrajectory_posIndexSet_nonneg_of_inHyperbox {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {XBar : {l // l ∈ negIndexSet r} → ℝ} {X₀ : Fin n → ℝ}
    (hH : ∀ t : ℕ, inHyperbox r XBar
      (stateNeg r (orthantErrorTrajectory C D p vThreshold β r X₀ t)))
    (hdp : ∀ i : {i // i ∈ posIndexSet r},
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
        (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) i ≤ (D *ᵥ p) i.1)
    (hX₀ : ∀ i ∈ posIndexSet r, 0 ≤ X₀ i) (t : ℕ) :
    ∀ i ∈ posIndexSet r, 0 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t i := by
  have hA_pos : (submatrixPosPos C r).IsEntrywiseNonneg := submatrixPosPos_isEntrywiseNonneg hC r
  induction t with
  | zero => exact hX₀
  | succ t ih =>
    intro i hi
    let iPos : {k // k ∈ posIndexSet r} := ⟨i, hi⟩
    let Xt := orthantErrorTrajectory C D p vThreshold β r X₀ t
    have hstep := congr_fun (statePos_orthantErrorStep_eq C D p vThreshold β r Xt) iPos
    simp only [statePos_apply, Pi.add_apply, offsetVecPos_apply] at hstep
    rw [orthantErrorTrajectory_succ]
    change 0 ≤ orthantErrorStep C D p vThreshold β r Xt iPos.1
    rw [hstep, offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β hi (ih i hi)]
    have hbox : (submatrixPosNeg C r *ᵥ XBar) iPos ≤
        (submatrixPosNeg C r *ᵥ stateNeg r Xt) iPos :=
      submatrixPosNeg_mulVec_le_of_inHyperbox hC (hH t) iPos
    have hci_pos : 0 < externalShare C i := hC.externalShare_pos i
    have hci_ne : externalShare C i ≠ 0 := hC.externalShare_ne_zero i
    have hmul : -(submatrixPosNeg C r *ᵥ XBar) iPos ≤
        externalShare C i *
          ((D *ᵥ p) i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i) := by
      have h1 := mul_le_mul_of_nonneg_left (hdp iPos) hci_pos.le
      calc -(submatrixPosNeg C r *ᵥ XBar) iPos
          = -(externalShare C i *
              ((externalShare C i)⁻¹ * (submatrixPosNeg C r *ᵥ XBar) iPos)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hci_ne, one_mul]
        _ ≤ externalShare C i *
              ((D *ᵥ p) i -
                (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i) := by
              linarith
    have hsum_nonneg : 0 ≤ (submatrixPosNeg C r *ᵥ stateNeg r Xt) iPos +
        externalShare C i *
          ((D *ᵥ p) i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i) := by
      linarith [hbox, hmul]
    rw [add_assoc]
    exact add_nonneg (hA_pos.mulVec_nonneg (fun j ↦ ih j.1 j.2) iPos) hsum_nonneg

/-- **Counterexample to printed Theorem 3 (`\label{pos_sub1}`, line 457) omitting
`(externalShare C i.1)⁻¹`**: on a non-degenerate two-company network (`c₀₁ = c₁₀ = 1 / 2`,
`externalShare C i = 1 / 2`) with `vThreshold = 0`, `β = 0`, `r = ![true, false]`, `XBar = 1`,
`D = 1`, `p = ![1 / 2, 0]`, and `X₀ = ![0, 1]`, we have `stateNeg r (X t) ≤ 1` (`inHyperbox r XBar`)
for all `t : ℕ` and `(D *ᵥ p) 0 = 1 / 2 ≥ -((submatrixPosNeg C r *ᵥ XBar) ⟨0, _⟩) = 1 / 2`, yet
`X 1 0 = -1 / 4 < 0`. -/
theorem counterexample_thm3_missing_inv_externalShare :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ)
      (vThreshold : Fin 2 → ℝ) (β : ℝ) (r : Orthant 2)
      (XBar : {l // l ∈ negIndexSet r} → ℝ) (X₀ : Fin 2 → ℝ) (i₀ : {i // i ∈ posIndexSet r}),
      IsCrossHoldingMatrix C ∧
      (∀ t : ℕ, inHyperbox r XBar
        (stateNeg r (orthantErrorTrajectory C D p vThreshold β r X₀ t))) ∧
      (∀ i : {i // i ∈ posIndexSet r},
        (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
          (submatrixPosNeg C r *ᵥ XBar) i ≤ (D *ᵥ p) i.1) ∧
      (∀ i ∈ posIndexSet r, 0 ≤ X₀ i) ∧
      orthantErrorTrajectory C D p vThreshold β r X₀ 1 i₀.1 < 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i ≠ j then (1 / 2 : ℝ) else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p : Fin 2 → ℝ := ![1 / 2, 0]
  let vThreshold : Fin 2 → ℝ := 0
  let β : ℝ := 0
  let r : Orthant 2 := ![true, false]
  let XBar : {l // l ∈ negIndexSet r} → ℝ := fun _ ↦ 1
  let X₀ : Fin 2 → ℝ := ![0, 1]
  have hc_share : ∀ i : Fin 2, externalShare C i = 1 / 2 := by
    intro i; fin_cases i <;> norm_num [C, externalShare_def, Fin.sum_univ_two]
  have hC : IsCrossHoldingMatrix C := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [C]
    · fin_cases i <;> fin_cases j <;> simp_all [C] <;> norm_num
    · rw [hc_share]; norm_num
  have hr0 : (0 : Fin 2) ∈ posIndexSet r := by simp [r]
  have hr1 : (1 : Fin 2) ∈ negIndexSet r := by simp [r]
  have ha00 : structureMatrix C r 0 0 = 0 := structureMatrix_diag_eq_zero hC r 0
  have ha11 : structureMatrix C r 1 1 = 0 := structureMatrix_diag_eq_zero hC r 1
  have ha01 : structureMatrix C r 0 1 = -1 / 2 := by
    rw [structureMatrix_apply hC, hc_share 0, hc_share 1]
    simp [C, r, signDiag_def]
    norm_num
  have ha10 : structureMatrix C r 1 0 = -1 / 2 := by
    rw [structureMatrix_apply hC, hc_share 1, hc_share 0]
    simp [C, r, signDiag_def]
    norm_num
  have hb_eval : ∀ Y : Fin 2 → ℝ,
      offsetVec C D p vThreshold β r Y 0 = 1 / 4 ∧
        offsetVec C D p vThreshold β r Y 1 = 0 := by
    intro Y
    refine ⟨?_, ?_⟩
    · suffices (Matrix.diagonal (externalShare C) *ᵥ
          (![1 / 2, 0] - (0 : Fin 2 → ℝ) - 0)) 0 = 1 / 4 by
        simpa [offsetVec_def, externalDiag_def, signMatrix_mulVec_apply,
          signDiag_eq_one_of_mem_posIndexSet hr0, bangBangInput_def, bangBangOffset_def,
          Matrix.vecHead, Matrix.vecTail, D, p, vThreshold, β] using this
      rw [Matrix.mulVec_diagonal, hc_share]
      norm_num
    · suffices -((Matrix.diagonal (externalShare C) *ᵥ
          (![1 / 2, 0] - (0 : Fin 2 → ℝ) - 0)) 1) = 0 by
        simpa [offsetVec_def, externalDiag_def, signMatrix_mulVec_apply,
          signDiag_eq_neg_one_of_mem_negIndexSet hr1, bangBangInput_def, bangBangOffset_def,
          Matrix.vecHead, Matrix.vecTail, D, p, vThreshold, β] using this
      rw [Matrix.mulVec_diagonal, hc_share]
      norm_num
  have hX_bound : ∀ t : ℕ,
      -1 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t 0 ∧
        orthantErrorTrajectory C D p vThreshold β r X₀ t 0 ≤ 1 ∧
        -1 ≤ orthantErrorTrajectory C D p vThreshold β r X₀ t 1 ∧
        orthantErrorTrajectory C D p vThreshold β r X₀ t 1 ≤ 1 := by
    intro t
    induction t with
    | zero => norm_num [X₀]
    | succ t ih =>
      obtain ⟨h0_lo, h0_hi, h1_lo, h1_hi⟩ := ih
      have h0_eq : orthantErrorTrajectory C D p vThreshold β r X₀ (t + 1) 0 =
          (-1 / 2) * orthantErrorTrajectory C D p vThreshold β r X₀ t 1 + 1 / 4 := by
        rw [orthantErrorTrajectory_succ, orthantErrorStep_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, ha00, ha01, (hb_eval _).1]
        ring
      have h1_eq : orthantErrorTrajectory C D p vThreshold β r X₀ (t + 1) 1 =
          (-1 / 2) * orthantErrorTrajectory C D p vThreshold β r X₀ t 0 := by
        rw [orthantErrorTrajectory_succ, orthantErrorStep_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, ha10, ha11, (hb_eval _).2]
        ring
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hneg_unique : ∀ l : {l // l ∈ negIndexSet r}, l.1 = 1 := by
    rintro ⟨l, hl⟩; fin_cases l
    · simp [r] at hl
    · rfl
  have hpos_unique : ∀ i : {i // i ∈ posIndexSet r}, i.1 = 0 := by
    rintro ⟨i, hi⟩; fin_cases i
    · rfl
    · simp [r] at hi
  have hsub_val : (submatrixPosNeg C r *ᵥ XBar) ⟨0, hr0⟩ = -1 / 2 := by
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ l : {l // l ∈ negIndexSet r},
        submatrixPosNeg C r ⟨0, hr0⟩ l * XBar l) =
        ∑ l ∈ negIndexSet r, structureMatrix C r 0 l := by
      rw [← Finset.sum_coe_sort (negIndexSet r) (fun l ↦ structureMatrix C r 0 l)]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [XBar]
    have hcard : negIndexSet r = {1} := by ext l; fin_cases l <;> simp [r]
    rw [hsum, hcard, Finset.sum_singleton, ha01]
  refine ⟨C, D, p, vThreshold, β, r, XBar, X₀, ⟨0, hr0⟩, hC,
    fun t l ↦ by rw [stateNeg_apply, hneg_unique l]; exact (hX_bound t).2.2.2, ?_, ?_, ?_⟩
  · intro i
    have hi0 : i = ⟨0, hr0⟩ := Subtype.ext (hpos_unique i)
    subst hi0
    rw [hsub_val]
    norm_num [D, p, vThreshold]
  · intro i hi
    have hi0 : i = 0 := hpos_unique ⟨i, hi⟩
    subst hi0
    simp [X₀]
  · have hb0 : offsetVec C D p vThreshold β r X₀ 0 = 1 / 4 := by
      rw [offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β hr0 (by simp [X₀]), hc_share 0]
      norm_num [D, p, vThreshold]
    rw [orthantErrorTrajectory_succ, orthantErrorTrajectory_zero, orthantErrorStep_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha00, ha01, hb0]
    norm_num [X₀]

end FinancialNetwork

end Papers.arxiv_2305_00838
